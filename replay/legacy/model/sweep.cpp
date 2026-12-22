// Enumerate capacity ranks and inspect ordered pairs on the geometric flip graph.
// stdin carries the generated words, full vertex degrees, and geometric neighbours.
#include <bitset>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <string>
#include <vector>

using std::vector;

struct State {
    std::string word;
    vector<int> degree, adjacent;
    unsigned order = 0;
};

unsigned comparison_bit(int i, int j, int n) {
    // i, j number horizontal segments from 1 on the bottom and top.
    return 1u << ((i - 1) * n + j - 1);
}

unsigned decode_order(const std::string& word, int m, int n) {
    int seen_bottom = 0, seen_top = 0;
    unsigned order = 0;
    for (char step : word) {
        if (step == 'B') {
            if (++seen_bottom > m) throw std::runtime_error("too many bottom segments");
        } else if (step == 'T') {
            if (++seen_top > n) throw std::runtime_error("too many top segments");
            for (int i = 1; i <= seen_bottom; ++i)
                order |= comparison_bit(i, seen_top, n);
        } else {
            throw std::runtime_error("unknown horizontal edge label");
        }
    }
    if (seen_bottom != m || seen_top != n)
        throw std::runtime_error("wrong counts of horizontal edges");
    return order;
}

vector<int> capacities(int rank, int m, int n) {
    vector<int> cap(m + n + 2);
    for (int k = int(cap.size()) - 1; k >= 0; --k) {
        const int radix = k <= m ? n : m;
        cap[k] = 1 + rank % radix;
        rank /= radix;
    }
    if (rank != 0) throw std::runtime_error("capacity rank out of range");
    return cap;
}

vector<int> distances(const vector<State>& states, const vector<bool>& legal, int source) {
    vector<int> distance(states.size(), -1);
    std::queue<int> pending;
    distance[source] = 0;
    pending.push(source);
    while (!pending.empty()) {
        const int here = pending.front();
        pending.pop();
        for (int next : states[here].adjacent) {
            if (legal[next] && distance[next] < 0) {
                distance[next] = distance[here] + 1;
                pending.push(next);
            }
        }
    }
    return distance;
}

void check_table(const vector<State>& states, int m, int n, int rank) {
    const auto cap = capacities(rank, m, n);
    unsigned active = 0;
    for (int i = 1; i < m; ++i)
        for (int j = 1; j < n; ++j)
            if (cap[i] == 1 && cap[m + 1 + j] == 1)
                active |= comparison_bit(i, j, n);

    vector<bool> legal(states.size(), true);
    vector<int> vertices;
    for (int v = 0; v < int(states.size()); ++v) {
        for (int k = 0; k < int(cap.size()); ++k) {
            const bool end = k == 0 || k == m || k == m + 1 || k == m + n + 1;
            if (states[v].degree[k] > cap[k] + (end ? 2 : 3)) {
                legal[v] = false;
                break;
            }
        }
        if (legal[v]) vertices.push_back(v);
    }

    int ordered = 0, reachable = 0, reach_errors = 0, distance_errors = 0;
    vector<int> first;
    for (int source : vertices) {
        const auto distance = distances(states, legal, source);
        for (int target : vertices) {
            ++ordered;
            const int d = distance[target];
            const unsigned delta = states[source].order ^ states[target].order;
            const int hamming = std::bitset<32>(delta).count();
            const bool same = (delta & active) == 0;
            const bool reach_error = (d >= 0) != same;
            const bool distance_error = d >= 0 && d != hamming;
            reachable += d >= 0;
            reach_errors += reach_error;
            distance_errors += distance_error;
            if (first.empty() && (reach_error || distance_error))
                first = {source, target, d, hamming, int(same)};
        }
    }
    std::cout << rank << ' ' << vertices.size() << ' ' << ordered << ' ' << reachable
              << ' ' << reach_errors << ' ' << distance_errors;
    for (int value : first) std::cout << ' ' << value;
    std::cout << '\n';
}

int main() {
    int m, n, start, stop, count;
    if (!(std::cin >> m >> n >> start >> stop >> count) ||
        m < 2 || m > 3 || n < 2 || n > 3 || start < 0 || start >= stop || count <= 0)
        throw std::runtime_error("invalid unit header");

    vector<State> states(count);
    for (auto& state : states) {
        std::cin >> state.word;
        state.order = decode_order(state.word, m, n);
        state.degree.resize(m + n + 2);
        for (int& degree : state.degree) std::cin >> degree;
        int links = 0;
        if (!(std::cin >> links) || links < 0 || links >= count)
            throw std::runtime_error("invalid degree or neighbour count");
        state.adjacent.resize(links);
        for (int& other : state.adjacent)
            if (!(std::cin >> other) || other < 0 || other >= count)
                throw std::runtime_error("invalid neighbour");
    }
    for (int rank = start; rank < stop; ++rank) check_table(states, m, n, rank);
}
