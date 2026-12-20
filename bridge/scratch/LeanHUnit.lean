import LffiBridge.Statement
open LeanCFrontend
namespace Scratch
set_option maxRecDepth 100000 in
def unit : Embed.Included := include_c "fnv1a.c" using "../c/lean.json"
end Scratch
