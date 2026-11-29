module
public import NikodymStatement
public import NikodymTheorem

@[expose] public section
namespace NikodymEndpoint

theorem main : Statement := NikodymUniform.nikodym_uniform

end NikodymEndpoint
