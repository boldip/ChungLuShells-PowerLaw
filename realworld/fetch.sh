#!/bin/bash
# Downloads the raw data of the real-world experiment into raw/:
#  - six January snapshots of the CAIDA AS Relationships dataset (serial-1),
#    and the January 2026 snapshot of serial-2 (for robustness.py);
#  - the CAIDA AS Organizations file of January 2026 (names of the ASes);
#  - the Twitch Gamers social network from SNAP.
# The files are not redistributed here: please comply with the CAIDA
# Acceptable Use Agreement and with the SNAP terms.
set -e
cd "$(dirname "$0")"
mkdir -p raw
for d in 20040101 20080101 20120101 20160101 20200101 20260101; do
    if [[ ! -f raw/$d.as-rel.txt ]]; then
        curl -fsS -o raw/$d.as-rel.txt.bz2 https://publicdata.caida.org/datasets/as-relationships/serial-1/$d.as-rel.txt.bz2
        bunzip2 raw/$d.as-rel.txt.bz2
    fi
done
if [[ ! -f raw/20260101.as-rel2.txt ]]; then  # serial-2, for robustness.py
    curl -fsS -o raw/20260101.as-rel2.txt.bz2 https://publicdata.caida.org/datasets/as-relationships/serial-2/20260101.as-rel2.txt.bz2
    bunzip2 raw/20260101.as-rel2.txt.bz2
fi
if [[ ! -f raw/20260101.as-org2info.txt ]]; then
    curl -fsS -o raw/20260101.as-org2info.txt.gz https://publicdata.caida.org/datasets/as-organizations/20260101.as-org2info.txt.gz
    gunzip raw/20260101.as-org2info.txt.gz
fi
if [[ ! -f raw/large_twitch_edges.csv ]]; then
    curl -fsS -o raw/twitch_gamers.zip https://snap.stanford.edu/data/twitch_gamers.zip
    unzip -q -j -o raw/twitch_gamers.zip '*large_twitch_edges.csv' -d raw
    rm raw/twitch_gamers.zip
fi
(cd raw && sha256sum --ignore-missing -c ../SHA256SUMS)  # the files used in the paper (the web graph, if present)
ls -l raw
