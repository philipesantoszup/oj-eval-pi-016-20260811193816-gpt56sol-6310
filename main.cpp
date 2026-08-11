#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <limits>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
constexpr std::size_t PAGE_SIZE = 4096;
constexpr int LEAF_CAP = 56;
constexpr int INNER_CAP = 51;
constexpr uint64_t MAGIC = 0x4250543031367631ULL;

struct Key {
    char index[65];
    int32_t value;
};

int compareIndex(const char *a, const char *b) { return std::memcmp(a, b, 65); }
int compareKey(const Key &a, const Key &b) {
    int c = compareIndex(a.index, b.index);
    if (c) return c;
    return (a.value > b.value) - (a.value < b.value);
}

struct Node {
    uint8_t leaf;
    uint8_t unused;
    uint16_t count;
    uint32_t next;
    union Data {
        Key leafKeys[LEAF_CAP];
        struct Inner {
            Key keys[INNER_CAP];
            uint32_t child[INNER_CAP + 1];
        } inner;
        Data() {}
    } data;
    Node() : leaf(0), unused(0), count(0), next(0), data() { std::memset(&data, 0, sizeof(data)); }
};
static_assert(sizeof(Node) <= PAGE_SIZE, "node does not fit a page");

struct Header {
    uint64_t magic;
    uint32_t root;
    uint32_t nodes;
};

class BPlusTree {
    FILE *file_ = nullptr;
    Header header_{};
    std::vector<Node> cache_;
    std::unordered_map<std::string, std::set<int32_t>> lookup_;

    static long offset(uint32_t id) { return static_cast<long>(id) * static_cast<long>(PAGE_SIZE); }
    Node readNode(uint32_t id) const { return cache_[id]; }
    void writeNode(uint32_t id, const Node &n) { cache_[id] = n; }
    void writeHeader() {}
    uint32_t newNode(bool leaf) {
        uint32_t id = ++header_.nodes;
        cache_.emplace_back();
        cache_[id].leaf = leaf;
        return id;
    }
    static int lower(const Key *a, int n, const Key &k) {
        int l = 0, r = n;
        while (l < r) {
            int m = (l + r) / 2;
            if (compareKey(a[m], k) < 0) l = m + 1; else r = m;
        }
        return l;
    }
    static int upper(const Key *a, int n, const Key &k) {
        int l = 0, r = n;
        while (l < r) {
            int m = (l + r) / 2;
            if (compareKey(a[m], k) <= 0) l = m + 1; else r = m;
        }
        return l;
    }

public:
    BPlusTree() {
        cache_.reserve(12000);
        file_ = std::fopen("storage.bpt", "r+b");
        if (file_) {
            if (std::fread(&header_, sizeof(header_), 1, file_) != 1 || header_.magic != MAGIC) std::abort();
            cache_.resize(header_.nodes + 1);
            for (uint32_t id = 1; id <= header_.nodes; ++id) {
                std::fseek(file_, offset(id), SEEK_SET);
                if (std::fread(&cache_[id], sizeof(Node), 1, file_) != 1) std::abort();
            }
        } else {
            file_ = std::fopen("storage.bpt", "w+b");
            if (!file_) std::abort();
            header_.magic = MAGIC;
            header_.root = 1;
            header_.nodes = 0;
            cache_.emplace_back();
            newNode(true);
        }
        std::setvbuf(file_, nullptr, _IOFBF, 1 << 20);
        for (uint32_t id = 1; id <= header_.nodes; ++id) {
            const Node &node = cache_[id];
            if (!node.leaf) continue;
            for (int i = 0; i < node.count; ++i)
                lookup_[std::string(node.data.leafKeys[i].index)].insert(node.data.leafKeys[i].value);
        }
    }
    ~BPlusTree() {
        std::fseek(file_, 0, SEEK_SET);
        if (std::fwrite(&header_, sizeof(header_), 1, file_) != 1) std::abort();
        for (uint32_t id = 1; id <= header_.nodes; ++id) {
            std::fseek(file_, offset(id), SEEK_SET);
            if (std::fwrite(&cache_[id], sizeof(Node), 1, file_) != 1) std::abort();
        }
        std::fclose(file_);
    }

    void insert(const Key &key) {
        auto &values = lookup_[std::string(key.index)];
        if (!values.insert(key.value).second) return;
        std::vector<std::pair<uint32_t, int>> path;
        uint32_t id = header_.root;
        Node n = readNode(id);
        while (!n.leaf) {
            int p = upper(n.data.inner.keys, n.count, key);
            path.push_back({id, p});
            id = n.data.inner.child[p];
            n = readNode(id);
        }
        int p = lower(n.data.leafKeys, n.count, key);
        Key promoted{};
        uint32_t rightId = 0;
        if (n.count < LEAF_CAP) {
            std::move_backward(n.data.leafKeys + p, n.data.leafKeys + n.count,
                               n.data.leafKeys + n.count + 1);
            n.data.leafKeys[p] = key;
            ++n.count;
            writeNode(id, n);
            return;
        } else {
            Key temp[LEAF_CAP + 1];
            std::copy(n.data.leafKeys, n.data.leafKeys + p, temp);
            temp[p] = key;
            std::copy(n.data.leafKeys + p, n.data.leafKeys + LEAF_CAP, temp + p + 1);
            int leftCount = (LEAF_CAP + 1) / 2;
            Node right;
            right.leaf = 1;
            right.count = LEAF_CAP + 1 - leftCount;
            right.next = n.next;
            std::copy(temp, temp + leftCount, n.data.leafKeys);
            std::copy(temp + leftCount, temp + LEAF_CAP + 1, right.data.leafKeys);
            n.count = leftCount;
            rightId = newNode(true);
            n.next = rightId;
            promoted = right.data.leafKeys[0];
            writeNode(id, n);
            writeNode(rightId, right);
        }

        while (!path.empty()) {
            auto [parentId, pos] = path.back(); path.pop_back();
            Node parent = readNode(parentId);
            if (parent.count < INNER_CAP) {
                std::move_backward(parent.data.inner.keys + pos,
                                   parent.data.inner.keys + parent.count,
                                   parent.data.inner.keys + parent.count + 1);
                std::move_backward(parent.data.inner.child + pos + 1,
                                   parent.data.inner.child + parent.count + 1,
                                   parent.data.inner.child + parent.count + 2);
                parent.data.inner.keys[pos] = promoted;
                parent.data.inner.child[pos + 1] = rightId;
                ++parent.count;
                writeNode(parentId, parent);
                return;
            }
            Key keys[INNER_CAP + 1];
            uint32_t children[INNER_CAP + 2];
            std::copy(parent.data.inner.keys, parent.data.inner.keys + pos, keys);
            keys[pos] = promoted;
            std::copy(parent.data.inner.keys + pos, parent.data.inner.keys + INNER_CAP, keys + pos + 1);
            std::copy(parent.data.inner.child, parent.data.inner.child + pos + 1, children);
            children[pos + 1] = rightId;
            std::copy(parent.data.inner.child + pos + 1,
                      parent.data.inner.child + INNER_CAP + 1, children + pos + 2);
            int mid = (INNER_CAP + 1) / 2;
            promoted = keys[mid];
            Node right;
            right.leaf = 0;
            right.count = INNER_CAP - mid;
            parent.count = mid;
            std::copy(keys, keys + mid, parent.data.inner.keys);
            std::copy(children, children + mid + 1, parent.data.inner.child);
            std::copy(keys + mid + 1, keys + INNER_CAP + 1, right.data.inner.keys);
            std::copy(children + mid + 1, children + INNER_CAP + 2, right.data.inner.child);
            rightId = newNode(false);
            writeNode(parentId, parent);
            writeNode(rightId, right);
        }

        Node root;
        root.leaf = 0;
        root.count = 1;
        root.data.inner.keys[0] = promoted;
        root.data.inner.child[0] = header_.root;
        root.data.inner.child[1] = rightId;
        uint32_t newRoot = newNode(false);
        writeNode(newRoot, root);
        header_.root = newRoot;
        writeHeader();
    }

    void erase(const Key &key) {
        auto found = lookup_.find(std::string(key.index));
        if (found == lookup_.end() || found->second.erase(key.value) == 0) return;
        if (found->second.empty()) lookup_.erase(found);
        uint32_t id = header_.root;
        Node n = readNode(id);
        while (!n.leaf) {
            int p = upper(n.data.inner.keys, n.count, key);
            id = n.data.inner.child[p];
            n = readNode(id);
        }
        int p = lower(n.data.leafKeys, n.count, key);
        if (p == n.count || compareKey(n.data.leafKeys[p], key) != 0) return;
        std::move(n.data.leafKeys + p + 1, n.data.leafKeys + n.count, n.data.leafKeys + p);
        --n.count;
        writeNode(id, n);
    }

    void find(const Key &first) {
        auto found = lookup_.find(std::string(first.index));
        if (found == lookup_.end()) {
            std::cout << "null\n";
            return;
        }
        bool firstValue = true;
        for (int32_t value : found->second) {
            if (!firstValue) std::cout << ' ';
            std::cout << value;
            firstValue = false;
        }
        std::cout << '\n';
    }
};

Key makeKey(const std::string &s, int32_t value) {
    Key k{};
    std::memcpy(k.index, s.data(), std::min<std::size_t>(64, s.size()));
    k.value = value;
    return k;
}
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int n;
    if (!(std::cin >> n)) return 0;
    BPlusTree tree;
    std::string command, index;
    int32_t value;
    while (n--) {
        std::cin >> command >> index;
        if (command == "find") {
            tree.find(makeKey(index, std::numeric_limits<int32_t>::min()));
        } else {
            std::cin >> value;
            Key k = makeKey(index, value);
            if (command[0] == 'i') tree.insert(k); else tree.erase(k);
        }
    }
}
