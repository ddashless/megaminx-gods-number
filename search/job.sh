#!/bin/bash
# job.sh quarter chain target parts slack mids... : resumable join. Every part runs fj then resolve; finished parts are kept in res/.
q=$1;c=$2;b=$3;n=$4;s=$5;shift 5;R0=${c%%,*};R2=${c##*,};t=${q}_${R0}_${R2}_$b;mkdir -p res
for ((i=0;i<n;i++)); do f=res/$t.$i-$n
 [ -f $f ] && continue
 if [ ! -f $f.raw ]; then PART=$i/$n ./fj $q $c 1 $b $s $f.raw0 >> res/$t.log 2>> res/$t.err || { echo "fj failed $t $i" >> res/$t.log; exit 1; }; mv $f.raw0 $f.raw; fi
 ./resolve $q $R0 $R2 $b 3 $f.raw $f $* >> res/$t.log 2>>res/$t.err || { echo "resolve failed $t $i" >> res/$t.log; exit 1; }
 rm -f $f.raw
done
echo "FINISHED $t: $(grep -c 'not shown within' res/$t.log) parts, left over: $(ls -l res/$t.*-$n | awk '{s+=$5-4}END{print s/60}') states" | tee -a res/$t.log
