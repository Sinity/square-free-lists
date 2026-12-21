"""Verify failure of a prefix-tree injection. Standard library, no truncation."""
from functools import lru_cache
from itertools import permutations
from sys import argv

def go(a,omits):
 n=len(a)+len(omits)
 def sfchild(w,x):
  v=w+x
  return all(v[-i:]!=v[-2*i:-i] for i in range(1,len(v)//2+1))
 def kids(w,actual):
  if len(w)==n:return []
  alphabet='0123'.replace(omits[len(w)-len(a)],'') if actual else '012'
  return [w+x for x in alphabet if sfchild(w,x)]
 @lru_cache(None)
 def count(w,actual):
  if len(w)==n:return 1
  return sum(count(u,actual) for u in kids(w,actual))
 @lru_cache(None)
 def witness(t,v):
  ts=[u for u in kids(t,False) if count(u,False)]
  vs=kids(v,True)
  return any(all(witness(u,w) for u,w in zip(ts,sub)) for sub in permutations(vs,len(ts)))
 print(a,omits,n,count(a,False),count(a,True),witness(a,a),flush=True)
 assert not witness(a,a)
go('0','10000000112000000')
go('01','0000000223000000')
