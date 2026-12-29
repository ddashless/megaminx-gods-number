# Builds the runs one after the other, then the final theorem.
set -e
for r in Six0 Eight0 Eight1 Twelve0 Twelve1 Twelve2 Twelve3 Four0 Two0; do
  lake build Megaminx.Runs.$r
done
lake build
