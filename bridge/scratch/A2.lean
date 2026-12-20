import LffiBridge.Statement
open LeanCFrontend
set_option profiler true
def unit : Embed.Included := include_c "fnv1a.c" using "../c/lean.json"
