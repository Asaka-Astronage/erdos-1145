// A repeating list of masks on the ordered rank offsets -d,...,d.
#pragma once
#include <cstdlib>
#include <sstream>
#include <string>
#include <vector>
struct RankWord {
    int width;
    std::vector<unsigned> masks;
    bool symmetric=true;
    explicit RankWord(int d):width(d) {
        const char* text=std::getenv("ET_RANK_WORD");
        if(!text || !*text)return;
        if(d>14)std::exit(2);
        std::istringstream input(text);std::string token;
        while(std::getline(input,token,',')) {
            size_t pos=0;unsigned m=std::stoul(token,&pos);
            if(!m || pos!=token.size() || m>=(1u<<(2*d+1)))std::exit(2);
            masks.push_back(m);
            for(int e=1;e<=d;++e)
                if(bool(m&(1u<<(d+e)))!=bool(m&(1u<<(d-e))))symmetric=false;
        }
        if(masks.empty())std::exit(2);
    }
    bool accepts(size_t rank,int delta) const {
        if(delta < -width || delta>width)return false;
        return masks.empty() || (masks[rank%masks.size()] & (1u<<(width+delta)));
    }
};
