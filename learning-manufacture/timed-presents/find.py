"""Depth-limited search for a counterexample strategy (prints it)."""
import sys, itertools
sys.argv=[sys.argv[0]]+sys.argv[1:4]+(sys.argv[5:6] if len(sys.argv)>5 else [])
L=int(sys.argv.pop(4)) if False else None
