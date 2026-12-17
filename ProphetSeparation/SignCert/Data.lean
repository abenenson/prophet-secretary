module

public import ProphetSeparation.SignCert.Checker

/-!
# Depletion certificate

Generated certificate data; every inequality is checked by the Lean kernel
SHA-256 digests

* candidate.cpp `0ae5782f2e25ef3d49daa29b8f8cac9f80b01162aafb41d8ba371f40edb17611`
* tree `d0d76ffdcbdeabe1556a20bef9c9aeaf519df72c15901e33403f79b62ed34497`
-/

@[expose] public section
namespace ProphetSeparation.SignCert.Checker

def block1 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.splitA
    .prune
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 none
    (some ⟨false, 70368744177664, 0⟩)))
    (.splitB
    (.splitA
    .prune
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 none
    (some ⟨false, 16110766233460, -68499659623331⟩)))))

def block2 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.splitA
    .prune
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    .prune
    (.leaf 4 (some ⟨false, 4714634139258, -70210628697330⟩)
    (some ⟨false, 70368744177664, 0⟩)))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block3 : Tree :=
  .splitB block1 block2

def block4 : Tree :=
  .prune

def block5 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    .prune
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    .prune
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    .prune
    (.leaf 4 none
    none))
    (.splitA
    .prune
    (.leaf 4 none
    none))))

def block6 : Tree :=
  .splitA block4 block5

def block7 : Tree :=
  .prune

def block8 : Tree :=
  (.splitB
    (.splitA
    .prune
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))
    (.splitB
    (.leaf 4 none
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block9 : Tree :=
  (.splitB
    (.splitA
    .prune
    (.leaf 4 none
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block10 : Tree :=
  .splitP block8 block9

def block11 : Tree :=
  .splitA block7 block10

def block12 : Tree :=
  .splitB block6 block11

def block13 : Tree :=
  .splitP block3 block12

def block14 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 6022503374675, -70110552773769⟩)
    (some ⟨false, 70368744177664, 0⟩))))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))))

def block15 : Tree :=
  (.splitA
    (.leaf 4 none
    (some ⟨true, -1017202495319, 0⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block16 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))))
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block17 : Tree :=
  .splitB block15 block16

def block18 : Tree :=
  .splitP block14 block17

def block19 : Tree :=
  .splitA block13 block18

def block20 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    .prune
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block21 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.splitP
    (.leaf 4 (some ⟨false, 8424961047805, -69862580745950⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block22 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))))

def block23 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block24 : Tree :=
  .splitB block22 block23

def block25 : Tree :=
  .splitP block21 block24

def block26 : Tree :=
  .splitA block20 block25

def block27 : Tree :=
  .splitB block19 block26

def block28 : Tree :=
  (.leaf 2 none
    none)

def block29 : Tree :=
  (.splitA
    (.leaf 4 none
    (some ⟨true, -1819204951308, 0⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block30 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block31 : Tree :=
  .splitB block29 block30

def block32 : Tree :=
  (.splitA
    (.leaf 4 none
    (some ⟨true, -1775260126340, 0⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block33 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 4 none
    (some ⟨true, -1141521274508, 0⟩))
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.leaf 4 none
    (some ⟨true, 0, 0⟩)))

def block34 : Tree :=
  .splitB block32 block33

def block35 : Tree :=
  .splitP block31 block34

def block36 : Tree :=
  .splitA block28 block35

def block37 : Tree :=
  (.leaf 2 none
    none)

def block38 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 3362091116876, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block39 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))

def block40 : Tree :=
  .splitB block38 block39

def block41 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block42 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block43 : Tree :=
  .splitA block41 block42

def block44 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨true, 1400659968859, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 2561926497608, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block45 : Tree :=
  .splitB block43 block44

def block46 : Tree :=
  .splitP block40 block45

def block47 : Tree :=
  .splitA block37 block46

def block48 : Tree :=
  .splitB block36 block47

def block49 : Tree :=
  .splitP block27 block48

def block50 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨true, -2997575934696, 0⟩)))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))

def block51 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.leaf 2 none
    (some ⟨true, 0, 0⟩)))

def block52 : Tree :=
  .splitB block50 block51

def block53 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3506661698589, -70281316726945⟩))
    (.leaf 2 none
    (some ⟨true, -1847348649837, 0⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3432137381950, -70284995483623⟩))
    (.leaf 2 none
    (some ⟨true, -1802259225159, 0⟩))))
    (.leaf 2 none
    (some ⟨false, -4570879875091, -70220133966754⟩)))

def block54 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -1937467734887, 0⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.leaf 2 none
    (some ⟨true, -2349121389221, 0⟩)))

def block55 : Tree :=
  .splitB block53 block54

def block56 : Tree :=
  .splitP block52 block55

def block57 : Tree :=
  .splitA block49 block56

def block58 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block59 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    none)
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block60 : Tree :=
  .splitP block58 block59

def block61 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.splitB
    (.leaf 2 (some ⟨true, 3783845969469, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))))

def block62 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block63 : Tree :=
  .splitB block61 block62

def block64 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨true, 1669508379572, 0⟩)
    none)))

def block65 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))))

def block66 : Tree :=
  .splitA block64 block65

def block67 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block68 : Tree :=
  .splitB block66 block67

def block69 : Tree :=
  .splitP block63 block68

def block70 : Tree :=
  .splitA block60 block69

def block71 : Tree :=
  .splitB block57 block70

def block72 : Tree :=
  .prune

def block73 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨true, -1731684014145, 0⟩))
    (.leaf 4 none
    (some ⟨false, -2342261852657, -70329751645765⟩)))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨true, -1133587133723, 0⟩))
    (.splitA
    .prune
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 none
    (some ⟨true, -1522110030701, 0⟩)))
    (.leaf 4 none
    (some ⟨true, -1432447593884, 0⟩))))

def block74 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 none
    (some ⟨false, -2306544978712, -70330932081145⟩)))
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 none
    (some ⟨true, -1405857326018, 0⟩))))

def block75 : Tree :=
  .splitP block73 block74

def block76 : Tree :=
  .splitA block72 block75

def block77 : Tree :=
  .prune

def block78 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    .prune
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    .prune
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block79 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block80 : Tree :=
  .splitA block78 block79

def block81 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block82 : Tree :=
  .splitB block80 block81

def block83 : Tree :=
  (.splitA
    (.leaf 4 none
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, -1602316709000, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, -1584387204798, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block84 : Tree :=
  (.splitA
    (.leaf 4 none
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block85 : Tree :=
  .splitB block83 block84

def block86 : Tree :=
  .splitP block82 block85

def block87 : Tree :=
  .splitA block77 block86

def block88 : Tree :=
  .splitB block76 block87

def block89 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.splitA
    .prune
    (.leaf 4 none
    (some ⟨false, -2271340057090, -70332077827166⟩)))
    (.splitA
    .prune
    (.leaf 4 none
    (some ⟨true, -1379751563670, 0⟩))))
    (.leaf 2 none
    none)))

def block90 : Tree :=
  .prune

def block91 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, -1566657645111, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, -1549125681294, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block92 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block93 : Tree :=
  .splitB block91 block92

def block94 : Tree :=
  (.leaf 2 none
    none)

def block95 : Tree :=
  .splitP block93 block94

def block96 : Tree :=
  .splitA block90 block95

def block97 : Tree :=
  .splitB block89 block96

def block98 : Tree :=
  .splitP block88 block97

def block99 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3359125075336, -70288522789071⟩))
    (.leaf 2 none
    (some ⟨true, -1758252011987, 0⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3287595059738, -70291904767652⟩))
    (.leaf 2 none
    (some ⟨true, -1715300616257, 0⟩))))
    (.leaf 2 none
    (some ⟨false, -4298632068199, -70237325685733⟩)))

def block100 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -1884677656723, 0⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -1933425097945, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨true, -1834075030099, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block101 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -1833317584386, 0⟩))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, -2300067381637, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, -2271630289961, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))))

def block102 : Tree :=
  .splitP block100 block101

def block103 : Tree :=
  (.leaf 2 none
    (some ⟨true, -2181700641342, 0⟩))

def block104 : Tree :=
  .splitA block102 block103

def block105 : Tree :=
  .splitB block99 block104

def block106 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3217518074139, -70295147304661⟩))
    (.leaf 2 none
    (some ⟨true, -1673379246159, 0⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3148865307731, -70298256055291⟩))
    (.leaf 2 none
    (some ⟨true, -1632462695852, 0⟩))))
    (.leaf 2 none
    (some ⟨false, -4041487168552, -70252590974340⟩)))

def block107 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -1783347851875, 0⟩))
    (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))))

def block108 : Tree :=
  (.splitB
    (.leaf 2 none
    (some ⟨true, -1734729836440, 0⟩))
    (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))))

def block109 : Tree :=
  .splitP block107 block108

def block110 : Tree :=
  (.splitP
    (.leaf 2 none
    (some ⟨true, -2062407589291, 0⟩))
    (.leaf 2 none
    (some ⟨true, -1987229138557, 0⟩)))

def block111 : Tree :=
  .splitA block109 block110

def block112 : Tree :=
  .splitB block106 block111

def block113 : Tree :=
  .splitP block105 block112

def block114 : Tree :=
  .splitA block98 block113

def block115 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block116 : Tree :=
  (.splitA
    .prune
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block117 : Tree :=
  .splitB block115 block116

def block118 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.splitA
    .prune
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.splitA
    .prune
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.leaf 2 none
    none)))

def block119 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 none
    none)))

def block120 : Tree :=
  .splitB block118 block119

def block121 : Tree :=
  .splitP block117 block120

def block122 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block123 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block124 : Tree :=
  .splitP block122 block123

def block125 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block126 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨true, -2177706127467, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block127 : Tree :=
  .splitP block125 block126

def block128 : Tree :=
  .splitA block124 block127

def block129 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 749694400083, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block130 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)))

def block131 : Tree :=
  .splitA block129 block130

def block132 : Tree :=
  .splitB block128 block131

def block133 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -1917398354366, 0⟩)
    none))
    (.leaf 4 (some ⟨true, -2020968780036, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block134 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -1886674822593, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.leaf 4 (some ⟨true, -1950416125254, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block135 : Tree :=
  .splitP block133 block134

def block136 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨true, -2094650584863, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block137 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -2410270212420, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block138 : Tree :=
  .splitP block136 block137

def block139 : Tree :=
  .splitA block135 block138

def block140 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block141 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block142 : Tree :=
  .splitA block140 block141

def block143 : Tree :=
  .splitB block139 block142

def block144 : Tree :=
  .splitP block132 block143

def block145 : Tree :=
  .splitA block121 block144

def block146 : Tree :=
  .splitB block114 block145

def block147 : Tree :=
  .splitP block71 block146

def block148 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -7063203264999, -70013365272487⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4837855320446, -70202245783450⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block149 : Tree :=
  (.splitP
    (.leaf 2 none
    (some ⟨false, -9367073886075, -69742512744769⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -8800015050735, -69816329696198⟩))
    (.leaf 2 none
    (some ⟨false, -7809925054343, -69934006232926⟩))))

def block150 : Tree :=
  .splitA block148 block149

def block151 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block152 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, 0, -36661936643421⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))

def block153 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitP
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))))

def block154 : Tree :=
  .splitB block152 block153

def block155 : Tree :=
  .splitP block151 block154

def block156 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -7805681253410, -69934480031753⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨true, 0, 0⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block157 : Tree :=
  .splitA block155 block156

def block158 : Tree :=
  .splitB block150 block157

def block159 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5426619626675, -70159190107703⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4438266519235, -70228640506888⟩))
    (.leaf 2 none
    (some ⟨false, -5484232388566, -70154710121628⟩))))
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5018124790361, -70189590259025⟩))
    (.leaf 2 none
    (some ⟨false, -5868229230764, -70123633981965⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4068920199165, -70251007434444⟩))
    (.leaf 2 none
    (some ⟨false, -4945302662616, -70194758627098⟩)))))

def block160 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -7819813521050, -69932901224227⟩))
    (.leaf 2 none
    (some ⟨false, -6882060488483, -70031402960203⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -6941372005115, -70025548993407⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5706032674226, -70137018387312⟩))
    (.leaf 2 none
    (some ⟨false, -6361414296437, -70080614761077⟩)))))

def block161 : Tree :=
  .splitA block159 block160

def block162 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -2409899465677, 0⟩))
    (.leaf 2 none
    (some ⟨false, -4535709033225, -70222414517783⟩)))

def block163 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block164 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 2 (some ⟨true, -2345751727258, 0⟩)
    (some ⟨true, 0, 0⟩)))

def block165 : Tree :=
  .splitA block163 block164

def block166 : Tree :=
  .splitB block162 block165

def block167 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -2232745169085, 0⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -2122773139408, 0⟩)))
    (.leaf 2 none
    (some ⟨true, -2166651601961, 0⟩)))

def block168 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block169 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, -6819517554133⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -2171606888763, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 2 none
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -2105621329408, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -2041612461497, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block170 : Tree :=
  .splitA block168 block169

def block171 : Tree :=
  .splitB block167 block170

def block172 : Tree :=
  .splitP block166 block171

def block173 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5505393485629, -70153052675631⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 none
    (some ⟨false, -5493998571449, -70153945981950⟩))))

def block174 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4835995140888, -70202373949452⟩))
    (.leaf 2 none
    (some ⟨false, -5516028663308, -70152217248830⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4138628850100, -70246935224126⟩))
    (.leaf 2 none
    (some ⟨false, -3856888877316, -70262967239717⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -4517333569861, -70223598986096⟩)))))

def block175 : Tree :=
  .splitP block173 block174

def block176 : Tree :=
  .splitA block172 block175

def block177 : Tree :=
  .splitB block161 block176

def block178 : Tree :=
  .splitP block158 block177

def block179 : Tree :=
  .splitA block147 block178

def block180 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block181 : Tree :=
  (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))

def block182 : Tree :=
  .splitB block180 block181

def block183 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block184 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block185 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block186 : Tree :=
  .splitP block184 block185

def block187 : Tree :=
  .splitA block183 block186

def block188 : Tree :=
  (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block189 : Tree :=
  .splitB block187 block188

def block190 : Tree :=
  .splitP block182 block189

def block191 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block192 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))))

def block193 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block194 : Tree :=
  .splitB block192 block193

def block195 : Tree :=
  .splitP block191 block194

def block196 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 13275227862821, -69105198663571⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))

def block197 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    (some ⟨false, 70368744177664, 0⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 70368744177664, 0⟩)))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 70368744177664, 0⟩)))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block198 : Tree :=
  .splitB block196 block197

def block199 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))

def block200 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)))

def block201 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block202 : Tree :=
  .splitA block200 block201

def block203 : Tree :=
  .splitB block199 block202

def block204 : Tree :=
  .splitP block198 block203

def block205 : Tree :=
  .splitA block195 block204

def block206 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block207 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 11631912330844, -69400711615004⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block208 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))))
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block209 : Tree :=
  .splitP block207 block208

def block210 : Tree :=
  .splitA block206 block209

def block211 : Tree :=
  .splitB block205 block210

def block212 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)))

def block213 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)))

def block214 : Tree :=
  .splitA block212 block213

def block215 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block216 : Tree :=
  .splitB block214 block215

def block217 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)))

def block218 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block219 : Tree :=
  .splitA block217 block218

def block220 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block221 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)))

def block222 : Tree :=
  .splitA block220 block221

def block223 : Tree :=
  .splitB block219 block222

def block224 : Tree :=
  .splitP block216 block223

def block225 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))

def block226 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)))

def block227 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block228 : Tree :=
  .splitA block226 block227

def block229 : Tree :=
  .splitB block225 block228

def block230 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1796236082788, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block231 : Tree :=
  (.splitP
    (.leaf 2 none
    (some ⟨true, -1030145956179, 0⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -3565743689687, -70278343955168⟩))))

def block232 : Tree :=
  .splitA block230 block231

def block233 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block234 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -19450443748604⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block235 : Tree :=
  .splitA block233 block234

def block236 : Tree :=
  .splitB block232 block235

def block237 : Tree :=
  .splitP block229 block236

def block238 : Tree :=
  .splitA block224 block237

def block239 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block240 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block241 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block242 : Tree :=
  .splitA block240 block241

def block243 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block244 : Tree :=
  .splitB block242 block243

def block245 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block246 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block247 : Tree :=
  .splitA block245 block246

def block248 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block249 : Tree :=
  .splitB block247 block248

def block250 : Tree :=
  .splitP block244 block249

def block251 : Tree :=
  .splitA block239 block250

def block252 : Tree :=
  .splitB block238 block251

def block253 : Tree :=
  .splitP block211 block252

def block254 : Tree :=
  .splitA block190 block253

def block255 : Tree :=
  .splitB block179 block254

def block256 : Tree :=
  (.leaf 1 none
    none)

def block257 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3203076343524, -70295806838523⟩))
    (.leaf 2 none
    (some ⟨true, -1592526329621, 0⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨true, -1514517331580, 0⟩))
    (.leaf 2 none
    (some ⟨true, -1553546066495, 0⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3857410319530, -70262938614665⟩))
    (.leaf 2 none
    (some ⟨false, -3739393124736, -70269318313188⟩))))

def block258 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨true, -1687425927507, 0⟩))
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))))
    (.splitB
    (.leaf 2 none
    (some ⟨true, -1641399496636, 0⟩))
    (.leaf 2 none
    (some ⟨true, -1721708884583, 0⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨true, -1914696021730, 0⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3037459580503, -70303157798482⟩))
    (.leaf 2 none
    (some ⟨true, -1862671449709, 0⟩)))))

def block259 : Tree :=
  .splitB block257 block258

def block260 : Tree :=
  (.splitB
    (.splitA
    .prune
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3553981079577, -70278939773075⟩))
    .prune))
    (.splitA
    .prune
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -2934959406813, -70307511479370⟩))
    (.leaf 2 none
    (some ⟨true, -1792158023159, 0⟩)))
    .prune)))

def block261 : Tree :=
  .splitP block259 block260

def block262 : Tree :=
  .splitA block256 block261

def block263 : Tree :=
  (.leaf 1 none
    none)

def block264 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, -2151333690549, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, -1944177350810, 0⟩)
    none)))

def block265 : Tree :=
  (.splitB
    (.splitA
    .prune
    (.splitP
    (.leaf 4 (some ⟨true, -1832298045606, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    .prune))
    (.splitA
    .prune
    (.leaf 4 (some ⟨true, -1869308689364, 0⟩)
    none)))

def block266 : Tree :=
  .splitP block264 block265

def block267 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -1956450143755, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, -1918775298760, 0⟩)
    (some ⟨true, 0, 0⟩)))
    (.leaf 4 none
    (some ⟨true, 0, 0⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, -1980746936038, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block268 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -2258105189526, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.splitB
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 none
    (some ⟨true, 0, 0⟩)))

def block269 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨true, -1898560991303, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block270 : Tree :=
  .splitB block268 block269

def block271 : Tree :=
  .splitP block267 block270

def block272 : Tree :=
  .splitA block266 block271

def block273 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitB
    (.splitA
    .prune
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    .prune
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block274 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block275 : Tree :=
  .splitA block273 block274

def block276 : Tree :=
  .splitB block272 block275

def block277 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨true, -1814203170476, 0⟩))
    (.splitA
    (.leaf 4 none
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))))
    .prune))

def block278 : Tree :=
  (.splitA
    .prune
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, -1828993107103, 0⟩)
    none))
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    .prune))

def block279 : Tree :=
  .splitB block277 block278

def block280 : Tree :=
  .splitP block276 block279

def block281 : Tree :=
  .splitA block263 block280

def block282 : Tree :=
  .splitB block262 block281

def block283 : Tree :=
  .prune

def block284 : Tree :=
  .splitP block282 block283

def block285 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4638227700405, -70215717620349⟩))
    (.leaf 2 none
    (some ⟨false, -5333540756370, -70166327395280⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3810077594573, -70265521174078⟩))
    (.leaf 2 none
    (some ⟨false, -3646264788806, -70274212270444⟩)))
    (.leaf 2 none
    (some ⟨false, -4454878816856, -70227588680437⟩))))

def block286 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4284965957706, -70238160738182⟩))
    (.leaf 2 none
    (some ⟨false, -4843996676611, -70201822293573⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨true, -1829589171890, 0⟩))
    (.leaf 2 none
    (some ⟨true, -1748018262814, 0⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4115858873116, -70248273024168⟩))
    (.leaf 2 none
    (some ⟨false, -3903614394942, -70260386789407⟩)))))

def block287 : Tree :=
  .splitP block285 block286

def block288 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5900895094621, -70120892708406⟩))
    (.leaf 2 none
    (some ⟨false, -6355054541162, -70081191762985⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5053520568353, -70187050707425⟩))
    (.leaf 2 none
    (some ⟨false, -5538179106276, -70150472053495⟩))))
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5267886134392, -70171287096764⟩))
    (.leaf 2 none
    (some ⟨false, -5575646420979, -70147504047754⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4469112670628, -70226684309304⟩))
    (.leaf 2 none
    (some ⟨false, -4812218292672, -70204007807568⟩)))))

def block289 : Tree :=
  .splitA block287 block288

def block290 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -2018036224225, 0⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -1918275785559, 0⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3718430729424, -70270430694937⟩))
    (.leaf 2 none
    (some ⟨true, -1870458159013, 0⟩))))

def block291 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -1912951466631, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1894796981776, 0⟩)
    (some ⟨true, 0, 0⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block292 : Tree :=
  (.splitB
    (.leaf 2 none
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block293 : Tree :=
  (.splitB
    (.leaf 2 none
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block294 : Tree :=
  .splitP block292 block293

def block295 : Tree :=
  .splitA block291 block294

def block296 : Tree :=
  .splitB block290 block295

def block297 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -2861152611580, -70310553709061⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, -1818836693747, 0⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -2727307458377, -70315872682979⟩))
    (.leaf 2 none
    (some ⟨true, -1726793544704, 0⟩))))
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3515506684763, -70280874851490⟩))
    (.leaf 2 none
    (some ⟨false, -3125391567162, -70299303586119⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3322815965057, -70290248621013⟩))
    (.leaf 2 none
    (some ⟨false, -2946157523004, -70307043125075⟩)))))

def block298 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -1815014733848, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1792223316942, 0⟩)
    (some ⟨true, 0, 0⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -1759027638384, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -1722006412718, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1695148005466, 0⟩)
    (some ⟨true, 0, 0⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, -1694660274339, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -1658231810409, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block299 : Tree :=
  (.splitB
    (.leaf 2 none
    (some ⟨true, -1719626040244, 0⟩))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, 0, 0⟩))))

def block300 : Tree :=
  (.splitB
    (.leaf 2 none
    (some ⟨true, -1615770251585, 0⟩))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, 0, 0⟩))))

def block301 : Tree :=
  .splitP block299 block300

def block302 : Tree :=
  .splitA block298 block301

def block303 : Tree :=
  .splitB block297 block302

def block304 : Tree :=
  .splitP block296 block303

def block305 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4383743496554, -70232064971051⟩))
    (.leaf 2 none
    (some ⟨false, -4104072496518, -70248962597926⟩)))
    (.leaf 2 none
    (some ⟨false, -4754716214151, -70207925698345⟩)))

def block306 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨true, 0, 0⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3537406805915, -70279775968844⟩))
    (.leaf 2 none
    (some ⟨false, -3167419700591, -70297422496004⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4172842275926, -70244911164309⟩))
    (.leaf 2 none
    (some ⟨false, -3852190995095, -70263224959283⟩))))

def block307 : Tree :=
  .splitB block305 block306

def block308 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3840569601073, -70263861139855⟩))
    (.leaf 2 none
    (some ⟨false, -3592327249019, -70276990132457⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4249784052254, -70240298210149⟩))
    (.leaf 2 none
    (some ⟨false, -3939914438093, -70258360579805⟩))))

def block309 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3298296836975, -70291403422585⟩))
    (.leaf 2 none
    (some ⟨false, -2944692010222, -70307104520855⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3074064770030, -70301566717472⟩))
    (.leaf 2 none
    (some ⟨true, -1441715966685, 0⟩))))
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -3395310546683, -70286784130682⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3448984746567, -70284170773791⟩))
    (.leaf 2 none
    (some ⟨false, -3128074492469, -70299184256370⟩)))))

def block310 : Tree :=
  .splitB block308 block309

def block311 : Tree :=
  .splitP block307 block310

def block312 : Tree :=
  .splitA block304 block311

def block313 : Tree :=
  .splitB block289 block312

def block314 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 2 none
    none)
    (.leaf 2 none
    (some ⟨false, -4395858021441, -70231307757985⟩)))
    (.splitA
    (.leaf 2 none
    none)
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3701272434727, -70271336542757⟩))
    .prune)))
    .prune)

def block315 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4697402737651, -70211783659595⟩))
    (.leaf 2 none
    (some ⟨false, -4884101699796, -70199043495816⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4071751103491, -70250843411967⟩))
    (.leaf 2 none
    none))
    (.leaf 2 none
    (some ⟨false, -4172366828865, -70244939406244⟩))))
    .prune)

def block316 : Tree :=
  .splitA block314 block315

def block317 : Tree :=
  (.splitA
    (.leaf 2 none
    none)
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3139840347354, -70298659729291⟩))
    (.leaf 2 none
    (some ⟨false, -2776366905880, -70313952697494⟩)))
    .prune))

def block318 : Tree :=
  (.splitA
    (.leaf 2 none
    none)
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨true, -1517948318062, 0⟩))
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))))
    .prune))

def block319 : Tree :=
  .splitB block317 block318

def block320 : Tree :=
  .prune

def block321 : Tree :=
  .splitP block319 block320

def block322 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3541294287687, -70279580191614⟩))
    (.leaf 2 none
    (some ⟨false, -3196975230539, -70296084574582⟩)))
    (.leaf 2 none
    none))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3650333272256, -70274001054038⟩))
    (.leaf 2 none
    (some ⟨false, -3379715053864, -70287535760589⟩))))

def block323 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -2863820203878, -70310445105840⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 2 none
    none))
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3184716358179, -70296641021171⟩))
    (.leaf 2 none
    (some ⟨false, -2880084499691, -70309780759266⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -2938917437610, -70307346141327⟩))
    (.leaf 2 none
    (some ⟨false, -2649971970681, -70318829666712⟩)))))

def block324 : Tree :=
  .splitB block322 block323

def block325 : Tree :=
  .prune

def block326 : Tree :=
  .splitP block324 block325

def block327 : Tree :=
  .splitA block321 block326

def block328 : Tree :=
  .splitB block316 block327

def block329 : Tree :=
  .splitP block313 block328

def block330 : Tree :=
  .splitA block284 block329

def block331 : Tree :=
  (.leaf 1 none
    none)

def block332 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block333 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block334 : Tree :=
  .splitB block332 block333

def block335 : Tree :=
  (.splitB
    (.splitA
    .prune
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune))
    (.splitA
    .prune
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune)))

def block336 : Tree :=
  .splitP block334 block335

def block337 : Tree :=
  .splitA block331 block336

def block338 : Tree :=
  (.splitA
    (.leaf 1 none
    none)
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block339 : Tree :=
  .splitB block337 block338

def block340 : Tree :=
  .prune

def block341 : Tree :=
  .splitP block339 block340

def block342 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block343 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -1726211068980, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block344 : Tree :=
  .splitA block342 block343

def block345 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block346 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block347 : Tree :=
  .splitA block345 block346

def block348 : Tree :=
  .splitB block344 block347

def block349 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block350 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -1671302534664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -1611808339497, 0⟩)
    (some ⟨true, 0, 0⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block351 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -1565711814696, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, -1531694802815, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1480023090947, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block352 : Tree :=
  .splitP block350 block351

def block353 : Tree :=
  .splitA block349 block352

def block354 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block355 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block356 : Tree :=
  .splitA block354 block355

def block357 : Tree :=
  .splitB block353 block356

def block358 : Tree :=
  .splitP block348 block357

def block359 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, 0, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.leaf 4 (some ⟨true, -1697313891353, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1633791603912, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨true, -1617909537450, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, -1606103933963, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.leaf 4 (some ⟨true, -1572579847769, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1513594239622, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block360 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -3270873693111, -70292684842913⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3336682560109, -70289591737572⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block361 : Tree :=
  .splitA block359 block360

def block362 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -1467592693075, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block363 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, -18359060583973⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block364 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -1376661346327, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1202035825841, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block365 : Tree :=
  .splitP block363 block364

def block366 : Tree :=
  .splitA block362 block365

def block367 : Tree :=
  .splitB block361 block366

def block368 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨true, -1502518362004, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨true, -1491143287337, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block369 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 none
    (some ⟨true, 0, 0⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -1411439803050, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1359931969567, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block370 : Tree :=
  .splitP block368 block369

def block371 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3066759689407, -70301885765240⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block372 : Tree :=
  .splitA block370 block371

def block373 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -1428536458103, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block374 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, -1278256712636, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1228282780498, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block375 : Tree :=
  .splitP block373 block374

def block376 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -1296198969289, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1243753371691, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨true, 0, 0⟩)))

def block377 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -1185781769774, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block378 : Tree :=
  .splitB block376 block377

def block379 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -1193311384828, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨false, -2154847277837, -70335743334031⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -2318588818280, -70330536063883⟩)))

def block380 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, -1030119247940, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block381 : Tree :=
  .splitB block379 block380

def block382 : Tree :=
  .splitP block378 block381

def block383 : Tree :=
  .splitA block375 block382

def block384 : Tree :=
  .splitB block372 block383

def block385 : Tree :=
  .splitP block367 block384

def block386 : Tree :=
  .splitA block358 block385

def block387 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block388 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block389 : Tree :=
  .splitP block387 block388

def block390 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block391 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block392 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block393 : Tree :=
  .splitP block391 block392

def block394 : Tree :=
  .splitA block390 block393

def block395 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 427797694376, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block396 : Tree :=
  .splitB block394 block395

def block397 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block398 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block399 : Tree :=
  .splitP block397 block398

def block400 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block401 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block402 : Tree :=
  .splitB block400 block401

def block403 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block404 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block405 : Tree :=
  .splitB block403 block404

def block406 : Tree :=
  .splitP block402 block405

def block407 : Tree :=
  .splitA block399 block406

def block408 : Tree :=
  (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)

def block409 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block410 : Tree :=
  .splitA block408 block409

def block411 : Tree :=
  .splitB block407 block410

def block412 : Tree :=
  .splitP block396 block411

def block413 : Tree :=
  .splitA block389 block412

def block414 : Tree :=
  .splitB block386 block413

def block415 : Tree :=
  (.splitA
    (.leaf 2 none
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.splitP
    (.leaf 4 (some ⟨true, -1430037579423, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    .prune))
    (.splitA
    (.leaf 4 none
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)))
    .prune))

def block416 : Tree :=
  (.splitA
    (.leaf 2 none
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune))
    (.splitA
    (.leaf 4 none
    none)
    (.leaf 4 (some ⟨true, 187835465269, 0⟩)
    none)))
    .prune))

def block417 : Tree :=
  .splitB block415 block416

def block418 : Tree :=
  .prune

def block419 : Tree :=
  .splitP block417 block418

def block420 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, -2016091817410, -70339857342230⟩)
    (some ⟨true, 0, 0⟩))
    (.leaf 4 none
    (some ⟨true, 0, 0⟩)))

def block421 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -1310231742433, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block422 : Tree :=
  .splitB block420 block421

def block423 : Tree :=
  (.leaf 2 none
    none)

def block424 : Tree :=
  .splitP block422 block423

def block425 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, -2508654387350, -70324013041821⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 none
    (some ⟨false, -2220820366063, -70333691173172⟩))
    (.leaf 4 none
    (some ⟨false, -2380659450540, -70328462358579⟩))))
    (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, -2307308464105, -70330907038036⟩))
    (.leaf 4 none
    (some ⟨false, -2435927833716, -70326569749494⟩)))
    (.splitA
    (.leaf 4 none
    (some ⟨true, -1037947653075, 0⟩))
    (.leaf 4 none
    (some ⟨false, -2172965003877, -70335185933026⟩)))))

def block426 : Tree :=
  .splitA block424 block425

def block427 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -609149467534, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block428 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, -672634990565, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block429 : Tree :=
  .splitB block427 block428

def block430 : Tree :=
  (.leaf 2 none
    none)

def block431 : Tree :=
  .splitP block429 block430

def block432 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, -1146434667919, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1089119678905, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, -1101055027694, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -1044584118176, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨true, -839893557035, 0⟩)))

def block433 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, -986393917826, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -953414515101, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨true, -944398150676, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -678754195304, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block434 : Tree :=
  .splitB block432 block433

def block435 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨true, 0, 0⟩))
    (.leaf 4 (some ⟨true, -1001761469743, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    .prune)
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -1974187895061, -70341045907041⟩))
    .prune))

def block436 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, -974398627225, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    .prune)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -891856715544, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    .prune))

def block437 : Tree :=
  .splitB block435 block436

def block438 : Tree :=
  .splitP block434 block437

def block439 : Tree :=
  .splitA block431 block438

def block440 : Tree :=
  .splitB block426 block439

def block441 : Tree :=
  .prune

def block442 : Tree :=
  .splitP block440 block441

def block443 : Tree :=
  .splitA block419 block442

def block444 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 2 none
    none)
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune)

def block445 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 none
    none))

def block446 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, -882869017837, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block447 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 357341984436, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block448 : Tree :=
  .splitB block446 block447

def block449 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    .prune)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨true, -813252940203, 0⟩)
    none))
    .prune))

def block450 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    .prune))

def block451 : Tree :=
  .splitB block449 block450

def block452 : Tree :=
  .splitP block448 block451

def block453 : Tree :=
  .splitA block445 block452

def block454 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 none
    none))

def block455 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 418410100652, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block456 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block457 : Tree :=
  .splitP block455 block456

def block458 : Tree :=
  .splitA block454 block457

def block459 : Tree :=
  .splitB block453 block458

def block460 : Tree :=
  .prune

def block461 : Tree :=
  .splitP block459 block460

def block462 : Tree :=
  .splitA block444 block461

def block463 : Tree :=
  .splitB block443 block462

def block464 : Tree :=
  .splitP block414 block463

def block465 : Tree :=
  .splitA block341 block464

def block466 : Tree :=
  .splitB block330 block465

def block467 : Tree :=
  .splitP block255 block466

def block468 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -10365283503766, -69601156994895⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    (some ⟨false, -12191160231727, -69304659073873⟩))))

def block469 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -10030278347899, -69650223785750⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -8941109728620, -69798400511489⟩))
    (.leaf 2 none
    (some ⟨false, -7997783823797, -69912771444488⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -10346986227933, -69603879440304⟩))))

def block470 : Tree :=
  .splitB block468 block469

def block471 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -9336918663149, -69746556237704⟩))
    (.leaf 2 none
    (some ⟨false, -8439060617915, -69860878988377⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -8017727733559, -69910487046880⟩))
    (.leaf 2 none
    (some ⟨false, -7181216174949, -70001359211019⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -10108452352187, -69638921216407⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -8764730572202, -69820768078976⟩))
    (.leaf 2 none
    (some ⟨false, -7974628713234, -69915416426047⟩)))))

def block472 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -7558046530016, -69961675864659⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -6099746071105, -70103874750327⟩))
    (.leaf 2 none
    (some ⟨false, -6595902695408, -70058933939749⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5303574992994, -70168598742138⟩))
    (.leaf 2 none
    (some ⟨false, -5822530058417, -70127443279078⟩)))))

def block473 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -8849402133542, -69810086943223⟩))
    (.leaf 2 none
    (some ⟨false, -8021527728708, -69910051137437⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -7208091216649, -69998596972753⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -6261367055257, -70089624337278⟩))
    (.leaf 2 none
    (some ⟨false, -6627450386739, -70055956624064⟩)))))

def block474 : Tree :=
  .splitA block472 block473

def block475 : Tree :=
  .splitB block471 block474

def block476 : Tree :=
  .splitP block470 block475

def block477 : Tree :=
  (.splitB
    (.splitA
    (.leaf 1 none
    (some ⟨false, -15486216318054, -68643552219359⟩))
    (.leaf 1 none
    (some ⟨false, -17365583184868, -68192350581212⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    (some ⟨false, -12012279079385, -69335887594091⟩)))
    (.leaf 1 none
    (some ⟨false, -41673596778681, -56701600406596⟩))))

def block478 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -11078850503873, -69491144965774⟩))
    (.leaf 2 none
    none))
    (.leaf 1 none
    none))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -9876522424473, -69672192888844⟩))
    (.leaf 2 none
    (some ⟨false, -9083090380009, -69780066109814⟩)))
    (.leaf 2 none
    none))
    (.leaf 1 none
    none)))

def block479 : Tree :=
  .splitP block477 block478

def block480 : Tree :=
  .splitA block476 block479

def block481 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))

def block482 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 none
    (some ⟨false, -6641043622647, -70054669342903⟩))))

def block483 : Tree :=
  .splitP block481 block482

def block484 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -10144333182756, -69633703487741⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -8992504756552, -69791797622248⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block485 : Tree :=
  .splitA block483 block484

def block486 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 11920037749440, -69351805003139⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 9881010748747, -69671556489895⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitP
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block487 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 10859918610179, -69525695429256⟩)
    none))
    (.splitP
    (.leaf 2 (some ⟨false, 10681674888711, -69553303147394⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 9163087717771, -69769606424416⟩)
    none))))

def block488 : Tree :=
  .splitB block486 block487

def block489 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block490 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block491 : Tree :=
  .splitA block489 block490

def block492 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block493 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 7236630084553, -69995652308988⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 7794439810010, -69935733821771⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block494 : Tree :=
  .splitA block492 block493

def block495 : Tree :=
  .splitB block491 block494

def block496 : Tree :=
  .splitP block488 block495

def block497 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitP
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block498 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 none
    (some ⟨false, -7653550896504, -69951292452792⟩)))

def block499 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block500 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))

def block501 : Tree :=
  .splitA block499 block500

def block502 : Tree :=
  .splitB block498 block501

def block503 : Tree :=
  .splitP block497 block502

def block504 : Tree :=
  .splitA block496 block503

def block505 : Tree :=
  .splitB block485 block504

def block506 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5453482464207, -70157107167799⟩))
    (.leaf 2 none
    (some ⟨false, -6206723654781, -70094484366565⟩)))
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block507 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -4333682865885, -70235171744357⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))

def block508 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4602844789121, -70218045949661⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block509 : Tree :=
  .splitB block507 block508

def block510 : Tree :=
  .splitP block506 block509

def block511 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -6083174000068, -70105314714552⟩))
    (.leaf 2 none
    (some ⟨false, -6709983109091, -70048099787340⟩))))

def block512 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5533428509909, -70150846937633⟩))
    (.leaf 2 none
    (some ⟨false, -5920339543071, -70119253681398⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -4573056837152, -70219992226613⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    none))))

def block513 : Tree :=
  .splitP block511 block512

def block514 : Tree :=
  .splitA block510 block513

def block515 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block516 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, -3985523094324, -70255788108924⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block517 : Tree :=
  .splitP block515 block516

def block518 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block519 : Tree :=
  .splitA block517 block518

def block520 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block521 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block522 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block523 : Tree :=
  .splitP block521 block522

def block524 : Tree :=
  .splitA block520 block523

def block525 : Tree :=
  .splitB block519 block524

def block526 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -21604392059183⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block527 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -1105553246336, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block528 : Tree :=
  .splitP block526 block527

def block529 : Tree :=
  (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block530 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block531 : Tree :=
  .splitP block529 block530

def block532 : Tree :=
  .splitA block528 block531

def block533 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block534 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 474563265057, 0⟩)
    none)))

def block535 : Tree :=
  .splitP block533 block534

def block536 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block537 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block538 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block539 : Tree :=
  .splitB block537 block538

def block540 : Tree :=
  .splitP block536 block539

def block541 : Tree :=
  .splitA block535 block540

def block542 : Tree :=
  .splitB block532 block541

def block543 : Tree :=
  .splitP block525 block542

def block544 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -5003918491384, -70190604477188⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))

def block545 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block546 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block547 : Tree :=
  .splitP block545 block546

def block548 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -4706461349963, -70211177021203⟩))))

def block549 : Tree :=
  .splitA block547 block548

def block550 : Tree :=
  .splitB block544 block549

def block551 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4912494467855, -70197062297825⟩))
    (.leaf 2 none
    none)))

def block552 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block553 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block554 : Tree :=
  .splitB block552 block553

def block555 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -3463523517120, -70283455819900⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block556 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block557 : Tree :=
  .splitB block555 block556

def block558 : Tree :=
  .splitP block554 block557

def block559 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -4428745114161, -70229241586787⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    none)))
    (.leaf 2 none
    none))

def block560 : Tree :=
  .splitA block558 block559

def block561 : Tree :=
  .splitB block551 block560

def block562 : Tree :=
  .splitP block550 block561

def block563 : Tree :=
  .splitA block543 block562

def block564 : Tree :=
  .splitB block514 block563

def block565 : Tree :=
  .splitP block505 block564

def block566 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    (some ⟨false, -9828947638825, -69678920380949⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))))

def block567 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))))
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩)))))

def block568 : Tree :=
  (.splitP
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))))

def block569 : Tree :=
  .splitA block567 block568

def block570 : Tree :=
  .splitB block566 block569

def block571 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -8304637803159, -69876985825805⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -7271841733742, -69992002935627⟩))
    (.leaf 2 none
    none)))
    (.leaf 2 none
    none))
    (.leaf 1 none
    none))

def block572 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    none))
    (.leaf 2 none
    none))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    none))
    (.leaf 2 none
    none)))
    (.leaf 2 none
    none))
    (.leaf 1 none
    none))

def block573 : Tree :=
  .splitB block571 block572

def block574 : Tree :=
  .splitP block570 block573

def block575 : Tree :=
  .splitA block565 block574

def block576 : Tree :=
  .splitB block480 block575

def block577 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -6870633685114, -70032524943104⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5922056716598, -70119108675074⟩))
    (.leaf 2 none
    (some ⟨false, -6217014275967, -70093572391724⟩))))
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5783961855519, -70130634835251⟩))
    (.leaf 2 none
    (some ⟨false, -5907433222015, -70120342197317⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5054673878423, -70186967658706⟩))
    (.leaf 2 none
    (some ⟨false, -5211019810211, -70175532984645⟩)))))

def block578 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -7254452382595, -69993807424444⟩))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -6433675966407, -70074017800471⟩))
    .prune))
    (.leaf 2 none
    none))

def block579 : Tree :=
  .splitA block577 block578

def block580 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5167202700601, -70178772954451⟩))
    (.leaf 2 none
    (some ⟨false, -5489872352181, -70154268998388⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -4257051918847, -70239858101378⟩)))
    (.leaf 2 none
    (some ⟨false, -4793181584581, -70205310108557⟩))))

def block581 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4363499848154, -70233325609831⟩))
    (.leaf 2 none
    (some ⟨false, -4551264890811, -70221408025154⟩)))
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3892629867420, -70260996220212⟩))
    (.leaf 2 none
    (some ⟨false, -3556198304587, -70278827613727⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4142706590414, -70246694863511⟩))
    (.leaf 2 none
    (some ⟨false, -3749667265983, -70268770819873⟩)))))

def block582 : Tree :=
  .splitP block580 block581

def block583 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5733304679503, -70134794322030⟩))
    .prune)
    (.splitA
    (.leaf 2 none
    (some ⟨false, -5062368288588, -70186413104333⟩))
    .prune))
    (.leaf 2 none
    none))

def block584 : Tree :=
  .splitA block582 block583

def block585 : Tree :=
  .splitB block579 block584

def block586 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4975640029190, -70192614735750⟩))
    (.leaf 2 none
    (some ⟨false, -4988810954184, -70191679865956⟩)))
    (.splitA
    (.leaf 2 none
    (some ⟨false, -4302070154147, -70237115185137⟩))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4557398431899, -70221010222542⟩))
    .prune)))

def block587 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    none)
    .prune)
    (.splitA
    (.leaf 2 none
    none)
    .prune))

def block588 : Tree :=
  .splitP block586 block587

def block589 : Tree :=
  .prune

def block590 : Tree :=
  .splitA block588 block589

def block591 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3843388942391, -70263706980054⟩))
    (.leaf 2 none
    (some ⟨false, -3525069108817, -70280395879075⟩)))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3954022407621, -70257568018979⟩))
    .prune))

def block592 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3406171883147, -70286258616062⟩))
    (.leaf 2 none
    (some ⟨false, -3118513315558, -70299609044732⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3114202597397, -70299800137154⟩))
    (.leaf 2 none
    (some ⟨false, -2842856363126, -70311295855219⟩))))
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3544551485242, -70279415990103⟩))
    (.leaf 2 none
    (some ⟨false, -3273206162587, -70292576269181⟩)))
    .prune))

def block593 : Tree :=
  .splitB block591 block592

def block594 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    none)
    .prune)
    (.splitA
    (.leaf 2 none
    none)
    .prune))

def block595 : Tree :=
  .splitP block593 block594

def block596 : Tree :=
  .prune

def block597 : Tree :=
  .splitA block595 block596

def block598 : Tree :=
  .splitB block590 block597

def block599 : Tree :=
  .splitP block585 block598

def block600 : Tree :=
  (.splitP
    .prune
    .prune)

def block601 : Tree :=
  .splitA block599 block600

def block602 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -3946439395184, -70257994372467⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -3439900028808, -70284615990509⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4360893889231, -70233487465940⟩))
    (.leaf 2 none
    (some ⟨false, -3932943741497, -70258751132280⟩))))

def block603 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3446738337653, -70284280973580⟩))
    (.splitA
    (.leaf 4 (some ⟨false, -2924303592334, -70307955493253⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -2722994886116, -70316039820169⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, -2593146745875, -70320948138487⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block604 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -3563796952178, -70278442700625⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3487515750636, -70282269393002⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block605 : Tree :=
  .splitA block603 block604

def block606 : Tree :=
  .splitB block602 block605

def block607 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3429734478406, -70285112780368⟩))
    (.leaf 2 none
    (some ⟨false, -3124939320460, -70299323690807⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3122618359478, -70299426823570⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))))

def block608 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3703482599997, -70271220095947⟩))
    (.leaf 2 none
    (some ⟨false, -3412957678987, -70285929438422⟩)))
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3341191847117, -70289377534463⟩))
    (.leaf 2 none
    (some ⟨false, -3069821223128, -70301752146013⟩))))

def block609 : Tree :=
  .splitA block607 block608

def block610 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -1078449831209, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.leaf 4 none
    (some ⟨false, -2630338152182, -70319566824225⟩))))

def block611 : Tree :=
  (.splitA
    (.leaf 4 none
    (some ⟨false, -2486795975335, -70324789391213⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block612 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.leaf 4 none
    (some ⟨false, -2367821677177, -70328895751651⟩)))

def block613 : Tree :=
  .splitB block611 block612

def block614 : Tree :=
  .splitP block610 block613

def block615 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3130584937587, -70299072505190⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    .prune)
    (.splitA
    (.leaf 4 none
    (some ⟨false, -2499156820337, -70324351204464⟩))
    .prune)))

def block616 : Tree :=
  .splitA block614 block615

def block617 : Tree :=
  .splitB block609 block616

def block618 : Tree :=
  .splitP block606 block617

def block619 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.splitP
    (.leaf 2 none
    (some ⟨false, -4694458614671, -70211980569249⟩))
    (.leaf 2 none
    none))
    .prune)
    (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 none
    (some ⟨false, -3928835979014, -70258980956113⟩)))
    (.leaf 2 none
    none))
    .prune))
    (.leaf 2 none
    none))

def block620 : Tree :=
  .splitA block618 block619

def block621 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block622 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block623 : Tree :=
  .splitB block621 block622

def block624 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -935096651437, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block625 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block626 : Tree :=
  .splitB block624 block625

def block627 : Tree :=
  .splitP block623 block626

def block628 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -3052733539915, -70302496222223⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))

def block629 : Tree :=
  (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))

def block630 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, -2539376662588, -70322910372843⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block631 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))

def block632 : Tree :=
  .splitA block630 block631

def block633 : Tree :=
  .splitB block629 block632

def block634 : Tree :=
  .splitP block628 block633

def block635 : Tree :=
  .splitA block627 block634

def block636 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block637 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block638 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block639 : Tree :=
  .splitB block637 block638

def block640 : Tree :=
  .splitP block636 block639

def block641 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, -28731189827313⟩)
    none))))

def block642 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block643 : Tree :=
  .splitB block641 block642

def block644 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block645 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block646 : Tree :=
  .splitA block644 block645

def block647 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block648 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block649 : Tree :=
  .splitA block647 block648

def block650 : Tree :=
  .splitB block646 block649

def block651 : Tree :=
  .splitP block643 block650

def block652 : Tree :=
  .splitA block640 block651

def block653 : Tree :=
  .splitB block635 block652

def block654 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, -968889056939, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block655 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, -2352491899974, -70329410199446⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, -2311970665566, -70330753932992⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block656 : Tree :=
  .splitA block654 block655

def block657 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block658 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, -857784842934, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, -786010809238, 0⟩)
    none)))

def block659 : Tree :=
  .splitA block657 block658

def block660 : Tree :=
  .splitB block656 block659

def block661 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, -926124817951, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨true, -735592790081, 0⟩)
    none)))

def block662 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.leaf 4 (some ⟨false, -2223903509494, -70333593753781⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block663 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block664 : Tree :=
  .splitP block662 block663

def block665 : Tree :=
  .splitA block661 block664

def block666 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block667 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -730224761642, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block668 : Tree :=
  .splitA block666 block667

def block669 : Tree :=
  .splitB block665 block668

def block670 : Tree :=
  .splitP block660 block669

def block671 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 none
    (some ⟨false, -2663385973704, -70318322877444⟩)))

def block672 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -2182090343451, -70334903418392⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block673 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    none))

def block674 : Tree :=
  .splitA block672 block673

def block675 : Tree :=
  .splitB block671 block674

def block676 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 none
    (some ⟨false, -2326392386170, -70330278370038⟩))
    (.leaf 4 none
    (some ⟨false, -2199490158240, -70334361447199⟩)))
    .prune)

def block677 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, -2105586894729, -70337235238316⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    .prune)))

def block678 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, -1989621899429, -70340611042546⟩)
    (some ⟨false, 0, -70368744177664⟩))
    .prune)
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    .prune))

def block679 : Tree :=
  .splitP block677 block678

def block680 : Tree :=
  .prune

def block681 : Tree :=
  .splitA block679 block680

def block682 : Tree :=
  .splitB block676 block681

def block683 : Tree :=
  .splitP block675 block682

def block684 : Tree :=
  .splitA block670 block683

def block685 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block686 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block687 : Tree :=
  .splitB block685 block686

def block688 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block689 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block690 : Tree :=
  .splitA block688 block689

def block691 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block692 : Tree :=
  .splitB block690 block691

def block693 : Tree :=
  .splitP block687 block692

def block694 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block695 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    .prune)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune))
    (.leaf 4 none
    none))

def block696 : Tree :=
  .splitA block694 block695

def block697 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block698 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune))
    (.leaf 4 none
    none))

def block699 : Tree :=
  .splitA block697 block698

def block700 : Tree :=
  .splitB block696 block699

def block701 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block702 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune))

def block703 : Tree :=
  .splitP block701 block702

def block704 : Tree :=
  .prune

def block705 : Tree :=
  .splitA block703 block704

def block706 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)))

def block707 : Tree :=
  .prune

def block708 : Tree :=
  .splitA block706 block707

def block709 : Tree :=
  .splitB block705 block708

def block710 : Tree :=
  .splitP block700 block709

def block711 : Tree :=
  .splitA block693 block710

def block712 : Tree :=
  .splitB block684 block711

def block713 : Tree :=
  .splitP block653 block712

def block714 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3630304823613, -70275038555871⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    none)))
    (.leaf 2 none
    none))
    .prune)

def block715 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    none))))
    (.leaf 4 none
    none))

def block716 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 none
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 none
    none))))
    (.leaf 4 none
    none))

def block717 : Tree :=
  .splitB block715 block716

def block718 : Tree :=
  (.leaf 2 none
    none)

def block719 : Tree :=
  .splitP block717 block718

def block720 : Tree :=
  .prune

def block721 : Tree :=
  .splitA block719 block720

def block722 : Tree :=
  .splitB block714 block721

def block723 : Tree :=
  (.leaf 2 none
    none)

def block724 : Tree :=
  .splitP block722 block723

def block725 : Tree :=
  .splitA block713 block724

def block726 : Tree :=
  .splitB block620 block725

def block727 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -2840547723400, -70311389161163⟩))
    (.splitA
    (.leaf 4 none
    (some ⟨false, -2516351239735, -70323738051811⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 none
    (some ⟨false, -2286590671570, -70331583660843⟩))
    (.leaf 4 none
    (some ⟨false, -2378869769519, -70328522917527⟩)))))

def block728 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -3011079560126, -70304292593156⟩))
    (.splitA
    (.leaf 4 none
    none)
    .prune))
    .prune)

def block729 : Tree :=
  .splitA block727 block728

def block730 : Tree :=
  (.splitA
    (.leaf 4 none
    (some ⟨false, -2254081847425, -70332633052990⟩))
    (.leaf 4 none
    (some ⟨false, -2375344444592, -70328642073561⟩)))

def block731 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.leaf 4 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))
    (.splitP
    (.leaf 4 none
    (some ⟨false, -2197378136751, -70334427462414⟩))
    (.leaf 4 none
    (some ⟨false, -2084585430439, -70337860791502⟩))))

def block732 : Tree :=
  .splitB block730 block731

def block733 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 none
    (some ⟨false, -2101931720417, -70337344563071⟩))
    (.leaf 4 none
    none))
    (.leaf 4 none
    (some ⟨false, -2141538504861, -70336149809139⟩)))

def block734 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 none
    (some ⟨false, -1928342941873, -70342317637678⟩))
    (.splitA
    (.leaf 4 (some ⟨false, -1767227733688, -70346549761013⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.leaf 4 none
    none))
    (.splitP
    (.leaf 4 none
    (some ⟨false, -1977157603245, -70340962496638⟩))
    (.splitB
    (.leaf 4 none
    (some ⟨false, -1936633743970, -70342089867185⟩))
    (.leaf 4 none
    (some ⟨false, -1827907173727, -70344999200410⟩)))))

def block735 : Tree :=
  .splitB block733 block734

def block736 : Tree :=
  .splitP block732 block735

def block737 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    .prune)
    (.splitA
    (.leaf 4 none
    none)
    .prune))
    .prune)

def block738 : Tree :=
  .splitA block736 block737

def block739 : Tree :=
  .splitB block729 block738

def block740 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    none)
    .prune)
    (.splitA
    (.leaf 2 none
    none)
    .prune))

def block741 : Tree :=
  .splitP block739 block740

def block742 : Tree :=
  .prune

def block743 : Tree :=
  .splitA block741 block742

def block744 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -792672014914, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block745 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨false, -1970412242970, -70341151772872⟩)
    (some ⟨false, -2022555282663, -70339671788188⟩))
    (.splitA
    (.leaf 4 (some ⟨true, -762964452039, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))))

def block746 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨false, -1869894141788, -70343895634518⟩)
    (some ⟨false, -1917057208604, -70342626115325⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -721926736155, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, -1783362463140, -70346142577021⟩)
    none)))))

def block747 : Tree :=
  .splitP block745 block746

def block748 : Tree :=
  .splitA block744 block747

def block749 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, -693975168016, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block750 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -690803370275, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block751 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, -701604189106, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, -674930817566, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block752 : Tree :=
  .splitP block750 block751

def block753 : Tree :=
  .splitA block749 block752

def block754 : Tree :=
  .splitB block748 block753

def block755 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -643459444272, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -731694499145, 0⟩)
    none)))
    (.leaf 4 none
    none))

def block756 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -1774292730357, -70346371921006⟩)
    (some ⟨false, -1816727038910, -70345288825959⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -705461366974, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨true, -622823932961, 0⟩)
    none))
    (.leaf 4 none
    none)))
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    .prune)
    (.splitA
    (.leaf 4 none
    none)
    .prune)))

def block757 : Tree :=
  .splitA block755 block756

def block758 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.leaf 4 none
    none))

def block759 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 none
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 none
    none)))

def block760 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 none
    none)
    .prune)
    (.splitA
    (.leaf 4 none
    none)
    .prune))

def block761 : Tree :=
  .splitP block759 block760

def block762 : Tree :=
  .splitA block758 block761

def block763 : Tree :=
  .splitB block757 block762

def block764 : Tree :=
  .splitP block754 block763

def block765 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    .prune)
    (.splitA
    (.leaf 4 none
    none)
    .prune))
    .prune)

def block766 : Tree :=
  .splitA block764 block765

def block767 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block768 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block769 : Tree :=
  .splitA block767 block768

def block770 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 362380964720, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block771 : Tree :=
  .splitB block769 block770

def block772 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 none
    none))

def block773 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 none
    none)))
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    .prune)
    (.splitA
    (.leaf 4 none
    none)
    .prune)))

def block774 : Tree :=
  .splitA block772 block773

def block775 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    .prune)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block776 : Tree :=
  .splitB block774 block775

def block777 : Tree :=
  .splitP block771 block776

def block778 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    .prune)
    (.splitA
    (.leaf 4 none
    none)
    .prune))
    .prune)

def block779 : Tree :=
  .splitA block777 block778

def block780 : Tree :=
  .splitB block766 block779

def block781 : Tree :=
  (.splitB
    (.leaf 2 none
    none)
    (.splitA
    (.leaf 2 none
    none)
    .prune))

def block782 : Tree :=
  .splitP block780 block781

def block783 : Tree :=
  .prune

def block784 : Tree :=
  .splitA block782 block783

def block785 : Tree :=
  .splitB block743 block784

def block786 : Tree :=
  .splitP block726 block785

def block787 : Tree :=
  (.splitP
    .prune
    .prune)

def block788 : Tree :=
  .splitA block786 block787

def block789 : Tree :=
  .splitB block601 block788

def block790 : Tree :=
  .splitP block576 block789

def block791 : Tree :=
  .splitA block467 block790

def block792 : Tree :=
  (.splitP
    (.splitB
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block793 : Tree :=
  (.splitB
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block794 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block795 : Tree :=
  .splitP block793 block794

def block796 : Tree :=
  .splitA block792 block795

def block797 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block798 : Tree :=
  .splitB block796 block797

def block799 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 1 none
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune)

def block800 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block801 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune)
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune))
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune)))

def block802 : Tree :=
  .splitP block800 block801

def block803 : Tree :=
  .splitA block799 block802

def block804 : Tree :=
  (.splitP
    (.splitB
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune)

def block805 : Tree :=
  (.splitP
    (.splitB
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block806 : Tree :=
  .splitA block804 block805

def block807 : Tree :=
  .splitB block803 block806

def block808 : Tree :=
  .splitP block798 block807

def block809 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 11503447167109, -69422120829135⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 9702163074779, -69696687071997⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block810 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 8412426140102, -69864091231324⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block811 : Tree :=
  .splitP block809 block810

def block812 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 2 (some ⟨false, 9622277309057, -69707760949044⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 7734364418423, -69942403191372⟩)
    none)
    (.leaf 2 (some ⟨false, 8231453592775, -69885644655333⟩)
    none)))

def block813 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -70368744177664, 0⟩)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -70368744177664, 0⟩)))))

def block814 : Tree :=
  .splitA block812 block813

def block815 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 10070720684215, -69644387728244⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 15470992529345, -68646984983307⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block816 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 7939127598497, -69919456591969⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 8875838116659, -69806730727547⟩)
    none)
    (.leaf 4 (some ⟨false, 7788756032318, -69936367053275⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 7746389393651, -69941072400296⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))))

def block817 : Tree :=
  .splitA block815 block816

def block818 : Tree :=
  .splitB block814 block817

def block819 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 6538002652953, -70064360972262⟩)
    none)
    (.leaf 4 (some ⟨false, 5632104885525, -70142993603780⟩)
    none))))

def block820 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block821 : Tree :=
  .splitA block819 block820

def block822 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 7159720669494, -70003561031395⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 10768182058174, -69539962699900⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block823 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 6204750850518, -70094659026380⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 13071020981140, -69144114483100⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 5591902950402, -70146210008344⟩)
    none))))

def block824 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 5130807160514, -70181443238388⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))

def block825 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 6129018119433, -70101321628291⟩)
    none)
    (.leaf 4 (some ⟨false, 5756912615070, -70132860445613⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 5220215194681, -70174849557820⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 5012380318690, -70190000717212⟩)
    none))))

def block826 : Tree :=
  .splitB block824 block825

def block827 : Tree :=
  .splitP block823 block826

def block828 : Tree :=
  .splitA block822 block827

def block829 : Tree :=
  .splitB block821 block828

def block830 : Tree :=
  .splitP block818 block829

def block831 : Tree :=
  .splitA block811 block830

def block832 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block833 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 19847056974946, -67511884039587⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 7430867427431, -69975298258867⟩)
    none)
    (.leaf 4 (some ⟨false, 6982993990236, -70021410668979⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block834 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block835 : Tree :=
  .splitB block833 block834

def block836 : Tree :=
  (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)

def block837 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 13991226335017, -68963800234498⟩)
    none)
    (.leaf 4 (some ⟨false, 12735203813273, -69206753579227⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 11618089401373, -69403026993087⟩)
    none)
    (.leaf 4 (some ⟨false, 10621601244406, -69562502428724⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block838 : Tree :=
  .splitA block836 block837

def block839 : Tree :=
  (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)

def block840 : Tree :=
  .splitB block838 block839

def block841 : Tree :=
  .splitP block835 block840

def block842 : Tree :=
  .splitA block832 block841

def block843 : Tree :=
  .splitB block831 block842

def block844 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block845 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block846 : Tree :=
  .splitA block844 block845

def block847 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block848 : Tree :=
  .splitB block846 block847

def block849 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block850 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 616395285502, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block851 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block852 : Tree :=
  .splitP block850 block851

def block853 : Tree :=
  .splitA block849 block852

def block854 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block855 : Tree :=
  .splitB block853 block854

def block856 : Tree :=
  .splitP block848 block855

def block857 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block858 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))

def block859 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 4328009017698, -70235521604699⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block860 : Tree :=
  .splitB block858 block859

def block861 : Tree :=
  .splitP block857 block860

def block862 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))))

def block863 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block864 : Tree :=
  .splitP block862 block863

def block865 : Tree :=
  .splitA block861 block864

def block866 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 4974951062200, -70192663570135⟩)
    none)
    (.leaf 4 (some ⟨false, 7538851134178, -69963746903079⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block867 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 4781114241570, -70206132949697⟩)
    none)
    (.leaf 4 (some ⟨false, 4460829065851, -70227210974000⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block868 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 9638829912090, -69705474068162⟩)
    none)
    (.leaf 4 (some ⟨false, 8877000926526, -69806582867892⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 4698311186975, -70211722875399⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 4408199654911, -70230534192357⟩)
    none))))

def block869 : Tree :=
  .splitB block867 block868

def block870 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 4032514789447, -70253106562019⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block871 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, 8188790371825, -69890656524229⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 4347672487527, -70234307151724⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block872 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 3841544991401, -70263807818965⟩)
    none)
    (.leaf 4 (some ⟨false, 4139894151982, -70246860666878⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune)))

def block873 : Tree :=
  .splitA block871 block872

def block874 : Tree :=
  .splitB block870 block873

def block875 : Tree :=
  .splitP block869 block874

def block876 : Tree :=
  .splitA block866 block875

def block877 : Tree :=
  .splitB block865 block876

def block878 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, -22324191758396⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block879 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 583400370474, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block880 : Tree :=
  .splitB block878 block879

def block881 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block882 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    .prune)))

def block883 : Tree :=
  .splitA block881 block882

def block884 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block885 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, -22726532916507⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    .prune)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)))

def block886 : Tree :=
  .splitA block884 block885

def block887 : Tree :=
  .splitB block883 block886

def block888 : Tree :=
  .splitP block880 block887

def block889 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.leaf 4 none
    none))

def block890 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 2971016525107, -70305997026918⟩)
    none)))
    (.leaf 4 none
    none))

def block891 : Tree :=
  .splitB block889 block890

def block892 : Tree :=
  (.leaf 2 none
    none)

def block893 : Tree :=
  .splitP block891 block892

def block894 : Tree :=
  .splitA block888 block893

def block895 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block896 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 534877599721, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block897 : Tree :=
  .splitP block895 block896

def block898 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 3482112486102, -70282537303199⟩)
    none)
    (.leaf 4 (some ⟨false, 3782529755993, -70267009512192⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    .prune)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)))
    (.leaf 4 none
    none))

def block899 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 4094517466949, -70249520168143⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 6305175579186, -70085696957775⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.leaf 4 none
    none))

def block900 : Tree :=
  .splitB block898 block899

def block901 : Tree :=
  (.leaf 2 none
    none)

def block902 : Tree :=
  .splitP block900 block901

def block903 : Tree :=
  .splitA block897 block902

def block904 : Tree :=
  .splitB block894 block903

def block905 : Tree :=
  .splitP block877 block904

def block906 : Tree :=
  .splitA block856 block905

def block907 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block908 : Tree :=
  (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)

def block909 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 9730163330999, -69692783548180⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block910 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block911 : Tree :=
  .splitP block909 block910

def block912 : Tree :=
  .splitA block908 block911

def block913 : Tree :=
  (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)

def block914 : Tree :=
  .splitB block912 block913

def block915 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 none
    none)))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block916 : Tree :=
  .splitP block914 block915

def block917 : Tree :=
  .splitA block907 block916

def block918 : Tree :=
  .splitB block906 block917

def block919 : Tree :=
  .splitP block843 block918

def block920 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩)))

def block921 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block922 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩)))

def block923 : Tree :=
  .splitA block921 block922

def block924 : Tree :=
  .splitB block920 block923

def block925 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 2 (some ⟨false, -5990351128098, -70113307228397⟩)
    (some ⟨false, 0, -70368744177664⟩))))
    (.splitP
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))))

def block926 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block927 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block928 : Tree :=
  .splitP block926 block927

def block929 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.splitA
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩))))
    (.splitB
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.leaf 4 (some ⟨false, -5946202501626, -70117065204921⟩)
    none)
    (.leaf 4 none
    none))))

def block930 : Tree :=
  .splitA block928 block929

def block931 : Tree :=
  .splitB block925 block930

def block932 : Tree :=
  .splitP block924 block931

def block933 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩)))
    (.splitB
    (.splitA
    (.leaf 2 none
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 none
    none))
    (.splitA
    (.splitP
    (.leaf 2 none
    none)
    .prune)
    (.leaf 2 none
    none))))

def block934 : Tree :=
  .splitA block932 block933

def block935 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 6828944324510, -70036602405843⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))

def block936 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 7613685567312, -69955642726113⟩)
    none)
    (.leaf 4 (some ⟨false, 19784545314586, -67530229703715⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 7168723047786, -70002639714554⟩)
    none)
    (.leaf 4 (some ⟨false, 18380430134103, -67925841512835⟩)
    none)))

def block937 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨true, 0, -31159127339592⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block938 : Tree :=
  .splitA block936 block937

def block939 : Tree :=
  .splitB block935 block938

def block940 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 6386641924464, -70078320200117⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 6097685835628, -70104053981146⟩)
    none)))
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))

def block941 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 6753824467915, -70043886329915⟩)
    none)
    (.leaf 4 (some ⟨false, 17048404896261, -68272337352947⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 6366710622313, -70080133796913⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block942 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨true, 2715439747461, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -30319754494421⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 2405767318889, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))))

def block943 : Tree :=
  .splitA block941 block942

def block944 : Tree :=
  .splitB block940 block943

def block945 : Tree :=
  .splitP block939 block944

def block946 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block947 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, -7640675656315, -69952699966881⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩)))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -7239847912463, -69995319553138⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block948 : Tree :=
  .splitP block946 block947

def block949 : Tree :=
  .splitA block945 block948

def block950 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block951 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block952 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨true, -2499646351731, 16720693407241⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block953 : Tree :=
  .splitB block951 block952

def block954 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 3285602633310, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 3832343762673, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 3609995279621, 0⟩)
    none))))

def block955 : Tree :=
  .splitP block953 block954

def block956 : Tree :=
  .splitA block950 block955

def block957 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 12773613842177, 69199674468543⟩)
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block958 : Tree :=
  .splitB block956 block957

def block959 : Tree :=
  (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)

def block960 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 2914180721515, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 3400188168820, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 3202225962609, 0⟩)
    none))))

def block961 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 2583347751077, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2662153764533, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 3015451322570, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2839243688864, 0⟩)
    none))))

def block962 : Tree :=
  .splitP block960 block961

def block963 : Tree :=
  .splitA block959 block962

def block964 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block965 : Tree :=
  .splitB block963 block964

def block966 : Tree :=
  .splitP block958 block965

def block967 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, -7203553151092, 28933149321405⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block968 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -34931684422987⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))

def block969 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block970 : Tree :=
  .splitB block968 block969

def block971 : Tree :=
  .splitP block967 block970

def block972 : Tree :=
  (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)

def block973 : Tree :=
  .splitA block971 block972

def block974 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -6482243919691, 70069541677587⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.leaf 4 (some ⟨false, -23111573670580, 66465143643949⟩)
    none))
    (.leaf 4 (some ⟨false, -6363907946402, 70080388360733⟩)
    none))

def block975 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 8492830318317⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.splitP
    (.leaf 4 (some ⟨false, -21044261020633, 67148337546338⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, -3981965911320, 21861550456608⟩)
    none)
    (.leaf 4 (some ⟨false, -2293540817553, 70331357356869⟩)
    none))))

def block976 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, -5846293486171, 70125466198914⟩)
    none))

def block977 : Tree :=
  .splitB block975 block976

def block978 : Tree :=
  .splitP block974 block977

def block979 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, -23526840198752, 66319287898799⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block980 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -5373257848253, 70163297080722⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, -5289503453235, 70169660896713⟩)
    none)))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block981 : Tree :=
  .splitP block979 block980

def block982 : Tree :=
  .splitA block978 block981

def block983 : Tree :=
  .splitB block973 block982

def block984 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, -34344238457291⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -12142814435828⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))

def block985 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block986 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -1815567518826, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, -36625189420257⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))))

def block987 : Tree :=
  .splitA block985 block986

def block988 : Tree :=
  .splitB block984 block987

def block989 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 861609512458, -23672396431772⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.leaf 4 (some ⟨false, -6673230999432, -70051610582268⟩)
    none)
    (.leaf 4 (some ⟨false, -6391710225727, -70077858111759⟩)
    none)))

def block990 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))

def block991 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, -9407172461587⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block992 : Tree :=
  .splitA block990 block991

def block993 : Tree :=
  .splitB block989 block992

def block994 : Tree :=
  .splitP block988 block993

def block995 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))))

def block996 : Tree :=
  .splitA block994 block995

def block997 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 8613636206326⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 8731034966479⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block998 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨false, -5475168495285, 70155418087912⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, -5226316753742, 70174395404100⟩)
    none))))

def block999 : Tree :=
  .splitA block997 block998

def block1000 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block1001 : Tree :=
  .splitB block999 block1000

def block1002 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 3330614389730, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 11620866516139, 69402562046048⟩)
    none))

def block1003 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 7857074323296⟩)
    none)))

def block1004 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block1005 : Tree :=
  .splitP block1003 block1004

def block1006 : Tree :=
  .splitA block1002 block1005

def block1007 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block1008 : Tree :=
  .splitB block1006 block1007

def block1009 : Tree :=
  .splitP block1001 block1008

def block1010 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -17366973949540, 68191996399706⟩)
    none)))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))

def block1011 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.splitB
    (.leaf 4 (some ⟨false, -780227772525, 70364418577605⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, -4972975850504, 70192803536629⟩)
    none))))

def block1012 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))))

def block1013 : Tree :=
  .splitA block1011 block1012

def block1014 : Tree :=
  .splitB block1010 block1013

def block1015 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block1016 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, -15531731302807, 68633268025636⟩)
    none)
    (.leaf 4 (some ⟨false, -15072942735492, 68735482499463⟩)
    none))))

def block1017 : Tree :=
  .splitP block1015 block1016

def block1018 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block1019 : Tree :=
  .splitA block1017 block1018

def block1020 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨false, -4873265783425, 70199796564844⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, -4903055223974, 70197722232364⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))))

def block1021 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, -4648791567518, 70215019006643⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))))

def block1022 : Tree :=
  .splitP block1020 block1021

def block1023 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, -4606703338258, 70217792912443⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block1024 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))
    (.leaf 4 (some ⟨false, -4378689139704, 70232380271206⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -4542645073330, 70221966170702⟩)
    none)
    (.leaf 4 (some ⟨false, -4504500200264, 70224423351760⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))))

def block1025 : Tree :=
  .splitP block1023 block1024

def block1026 : Tree :=
  .splitA block1022 block1025

def block1027 : Tree :=
  .splitB block1019 block1026

def block1028 : Tree :=
  .splitP block1014 block1027

def block1029 : Tree :=
  .splitA block1009 block1028

def block1030 : Tree :=
  .splitB block996 block1029

def block1031 : Tree :=
  .splitP block983 block1030

def block1032 : Tree :=
  .splitA block966 block1031

def block1033 : Tree :=
  .splitB block949 block1032

def block1034 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 5724170800522, -70135540389933⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 5377528537188, -70162969891341⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block1035 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 14038375859558, -68954217857701⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 12710653755029, -69211266700308⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1036 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 2129977707708, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block1037 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 4959303982585, -70193770814437⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 1884463940686, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, -27419921128012⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -26927738666276⟩)
    none))))

def block1038 : Tree :=
  .splitP block1036 block1037

def block1039 : Tree :=
  .splitA block1035 block1038

def block1040 : Tree :=
  .splitB block1034 block1039

def block1041 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 5055550739108, -70186904504086⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 4466068904150, -70226877943454⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 4525012908920, -70223104569049⟩)
    none))))

def block1042 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 none
    none))))

def block1043 : Tree :=
  .splitA block1041 block1042

def block1044 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 11537537315932, -69416463391799⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 10497613895594, -69581321197865⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1045 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 1666002366676, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, -26443796986253⟩)
    none)
    (.leaf 4 (some ⟨true, 1726155542379, 0⟩)
    none))))

def block1046 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 4315883576097, -70236267740385⟩)
    none))
    (.leaf 4 none
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 3945525925338, 0⟩)
    none)
    (.leaf 4 none
    none)))

def block1047 : Tree :=
  .splitP block1045 block1046

def block1048 : Tree :=
  .splitA block1044 block1047

def block1049 : Tree :=
  .splitB block1043 block1048

def block1050 : Tree :=
  .splitP block1040 block1049

def block1051 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩)))

def block1052 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))))

def block1053 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))

def block1054 : Tree :=
  .splitA block1052 block1053

def block1055 : Tree :=
  .splitB block1051 block1054

def block1056 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 4 none
    none))

def block1057 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 none
    none))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, -26765143582367⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 4 none
    none)))
    (.leaf 4 none
    none))
    (.leaf 4 none
    none))

def block1058 : Tree :=
  .splitB block1056 block1057

def block1059 : Tree :=
  .splitP block1055 block1058

def block1060 : Tree :=
  .splitA block1050 block1059

def block1061 : Tree :=
  (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)

def block1062 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 2505844451752, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2358379578693, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1063 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 2219271164964, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2088058076785, 0⟩)
    none)))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1064 : Tree :=
  .splitP block1062 block1063

def block1065 : Tree :=
  .splitA block1061 block1064

def block1066 : Tree :=
  (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)

def block1067 : Tree :=
  .splitB block1065 block1066

def block1068 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 1964304485545, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 1847598427210, 0⟩)
    none)))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block1069 : Tree :=
  (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)

def block1070 : Tree :=
  .splitB block1068 block1069

def block1071 : Tree :=
  .splitP block1067 block1070

def block1072 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -33128100079413⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -32587114234090⟩)
    none))))

def block1073 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2867012025788, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 2619660487341, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2698886757908, 0⟩)
    none)))

def block1074 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block1075 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -34363550134564⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block1076 : Tree :=
  .splitP block1074 block1075

def block1077 : Tree :=
  .splitA block1073 block1076

def block1078 : Tree :=
  .splitB block1072 block1077

def block1079 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -6646113979434⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, -29674487650799⟩)
    none)
    (.leaf 4 (some ⟨true, 2251115136215, 0⟩)
    none)))

def block1080 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 0, -32056328303177⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 none
    none))))

def block1081 : Tree :=
  .splitA block1079 block1080

def block1082 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 2465627717442, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2540341901908, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 2320370916950, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2390842932307, 0⟩)
    none)))

def block1083 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 1603071888296, -13284684580403⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 2643270481873, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block1084 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 2418037753312, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 2487636124213, 0⟩)
    none)
    (.leaf 4 none
    none)))

def block1085 : Tree :=
  .splitP block1083 block1084

def block1086 : Tree :=
  .splitA block1082 block1085

def block1087 : Tree :=
  .splitB block1081 block1086

def block1088 : Tree :=
  .splitP block1078 block1087

def block1089 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, -6283690003963, -70087626561866⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))

def block1090 : Tree :=
  (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block1091 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, -5872934984364, -70123240026477⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))))

def block1092 : Tree :=
  .splitP block1090 block1091

def block1093 : Tree :=
  (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)

def block1094 : Tree :=
  .splitA block1092 block1093

def block1095 : Tree :=
  .splitB block1089 block1094

def block1096 : Tree :=
  (.leaf 4 none
    none)

def block1097 : Tree :=
  .splitP block1095 block1096

def block1098 : Tree :=
  .splitA block1088 block1097

def block1099 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, 11250010682780, 69463640969782⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1100 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)))
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨true, 3232342503591, 0⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 2888122862669, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 2961960645804, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 11309963052799, 69453904806611⟩)
    none)))

def block1101 : Tree :=
  .splitA block1099 block1100

def block1102 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 5110116584910, 70182952813558⟩)
    none))

def block1103 : Tree :=
  .splitB block1101 block1102

def block1104 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 11042316662059, 69496959644838⟩)
    none)
    (.leaf 4 (some ⟨true, 2787812971398, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 10944492556151, 69512432268119⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 10687983257288, 69552334044469⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 4 (some ⟨false, 4751595845839, 70208136950494⟩)
    none))))
    (.leaf 4 (some ⟨false, 10168159060229, 69630228338469⟩)
    none))

def block1105 : Tree :=
  .splitP block1103 block1104

def block1106 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block1107 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 7958908311652⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 8013561805106⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block1108 : Tree :=
  .splitB block1106 block1107

def block1109 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 1222603452812, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 none
    none)))

def block1110 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 3163500115970, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 3069028627807, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, -540250817405, 4685294569596⟩)
    none))
    (.leaf 4 none
    none)))

def block1111 : Tree :=
  .splitB block1109 block1110

def block1112 : Tree :=
  .splitP block1108 block1111

def block1113 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))
    (.leaf 4 none
    none))

def block1114 : Tree :=
  .splitA block1112 block1113

def block1115 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 none
    none)))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block1116 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, -14478314429293, 68863187324056⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))

def block1117 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block1118 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 none
    none))

def block1119 : Tree :=
  .splitA block1117 block1118

def block1120 : Tree :=
  .splitB block1116 block1119

def block1121 : Tree :=
  (.leaf 4 none
    none)

def block1122 : Tree :=
  .splitP block1120 block1121

def block1123 : Tree :=
  .splitA block1115 block1122

def block1124 : Tree :=
  .splitB block1114 block1123

def block1125 : Tree :=
  (.leaf 4 none
    none)

def block1126 : Tree :=
  .splitP block1124 block1125

def block1127 : Tree :=
  .splitA block1105 block1126

def block1128 : Tree :=
  .splitB block1098 block1127

def block1129 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, -29174784176484⟩)
    none)
    (.leaf 4 (some ⟨true, 2118044616073, 0⟩)
    none))
    (.leaf 4 none
    none))
    (.leaf 4 none
    none))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 2183401672712, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 4 none
    none))
    (.leaf 4 none
    none)))

def block1130 : Tree :=
  (.leaf 4 none
    none)

def block1131 : Tree :=
  .splitP block1129 block1130

def block1132 : Tree :=
  (.leaf 4 none
    none)

def block1133 : Tree :=
  .splitA block1131 block1132

def block1134 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 4 none
    none))
    (.leaf 4 none
    none))

def block1135 : Tree :=
  .splitB block1133 block1134

def block1136 : Tree :=
  .splitP block1128 block1135

def block1137 : Tree :=
  .splitA block1071 block1136

def block1138 : Tree :=
  .splitB block1060 block1137

def block1139 : Tree :=
  .splitP block1033 block1138

def block1140 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩))
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩)))
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩)))

def block1141 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block1142 : Tree :=
  (.splitB
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none)))

def block1143 : Tree :=
  .splitP block1141 block1142

def block1144 : Tree :=
  (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    (some ⟨false, -70368744177664, 0⟩))

def block1145 : Tree :=
  .splitA block1143 block1144

def block1146 : Tree :=
  .splitB block1140 block1145

def block1147 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 none
    none)
    .prune)
    (.leaf 2 none
    none))
    (.splitA
    (.splitP
    (.leaf 2 none
    none)
    .prune)
    (.leaf 2 none
    none)))

def block1148 : Tree :=
  .splitP block1146 block1147

def block1149 : Tree :=
  .splitA block1139 block1148

def block1150 : Tree :=
  .splitB block934 block1149

def block1151 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 2 none
    (some ⟨false, 0, -70368744177664⟩))
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩))
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    (some ⟨false, 0, -70368744177664⟩)))
    (.leaf 4 none
    none)))
    (.leaf 2 none
    none))
    (.leaf 2 none
    none))

def block1152 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 4 none
    none))
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 3644891239818, -70274283525279⟩)
    none)))
    (.leaf 4 none
    none)))

def block1153 : Tree :=
  (.leaf 2 none
    none)

def block1154 : Tree :=
  .splitP block1152 block1153

def block1155 : Tree :=
  (.leaf 2 none
    none)

def block1156 : Tree :=
  .splitA block1154 block1155

def block1157 : Tree :=
  .splitB block1151 block1156

def block1158 : Tree :=
  (.leaf 2 none
    none)

def block1159 : Tree :=
  .splitP block1157 block1158

def block1160 : Tree :=
  (.leaf 1 none
    none)

def block1161 : Tree :=
  .splitA block1159 block1160

def block1162 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 4185812950631, -70244139450091⟩)
    none)
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 4253905437454, -70240048730554⟩)
    none)))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 4094510164421, -70249520593773⟩)
    none)
    (.leaf 4 none
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))))
    (.leaf 4 none
    none))

def block1163 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 7674096278003, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.leaf 4 none
    none))

def block1164 : Tree :=
  .splitB block1162 block1163

def block1165 : Tree :=
  (.leaf 2 none
    none)

def block1166 : Tree :=
  .splitP block1164 block1165

def block1167 : Tree :=
  (.leaf 2 none
    none)

def block1168 : Tree :=
  .splitA block1166 block1167

def block1169 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 none
    none))
    (.leaf 2 none
    none))

def block1170 : Tree :=
  .splitB block1168 block1169

def block1171 : Tree :=
  (.leaf 2 none
    none)

def block1172 : Tree :=
  .splitP block1170 block1171

def block1173 : Tree :=
  (.leaf 1 none
    none)

def block1174 : Tree :=
  .splitA block1172 block1173

def block1175 : Tree :=
  .splitB block1161 block1174

def block1176 : Tree :=
  .splitP block1150 block1175

def block1177 : Tree :=
  .splitA block919 block1176

def block1178 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))))

def block1179 : Tree :=
  (.splitB
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1180 : Tree :=
  .splitP block1178 block1179

def block1181 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1182 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block1183 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -5618582543217, 70144078063273⟩)
    none)
    (.leaf 4 (some ⟨false, -5549713748445, 70149560472264⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))

def block1184 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -5478493544425, 70155158510441⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))

def block1185 : Tree :=
  .splitP block1183 block1184

def block1186 : Tree :=
  .splitA block1182 block1185

def block1187 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))

def block1188 : Tree :=
  .splitB block1186 block1187

def block1189 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 5727798318354, 70135244232595⟩)
    none)))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 4 (some ⟨false, 5451052356630, 70157296023626⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1190 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))

def block1191 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block1192 : Tree :=
  (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block1193 : Tree :=
  .splitA block1191 block1192

def block1194 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))

def block1195 : Tree :=
  .splitB block1193 block1194

def block1196 : Tree :=
  .splitP block1190 block1195

def block1197 : Tree :=
  .splitA block1189 block1196

def block1198 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))

def block1199 : Tree :=
  .splitB block1197 block1198

def block1200 : Tree :=
  .splitP block1188 block1199

def block1201 : Tree :=
  .splitA block1181 block1200

def block1202 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1203 : Tree :=
  .splitB block1201 block1202

def block1204 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1205 : Tree :=
  (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1206 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨false, 5367943243961, 70163703882214⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 11059572391345, 69494215699309⟩)
    none))
    (.splitP
    (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.leaf 4 none
    none)))

def block1207 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 5107111510683, 70183171552438⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))

def block1208 : Tree :=
  .splitB block1206 block1207

def block1209 : Tree :=
  (.leaf 4 none
    none)

def block1210 : Tree :=
  .splitP block1208 block1209

def block1211 : Tree :=
  .splitA block1205 block1210

def block1212 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none))

def block1213 : Tree :=
  .splitB block1211 block1212

def block1214 : Tree :=
  (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none)))

def block1215 : Tree :=
  .splitP block1213 block1214

def block1216 : Tree :=
  .splitA block1204 block1215

def block1217 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1218 : Tree :=
  .splitB block1216 block1217

def block1219 : Tree :=
  .splitP block1203 block1218

def block1220 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, -22349505957798, 66725255642701⟩)
    none)
    (.leaf 2 (some ⟨false, -3473596782243, 70282958692245⟩)
    none))
    (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨false, -3827477673332, 70264575511431⟩)
    none)
    (.leaf 4 (some ⟨false, -16326521679863, 68448556208136⟩)
    none))
    (.leaf 4 (some ⟨false, -70368744177664, 0⟩)
    none))
    (.splitA
    (.leaf 4 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, -2897119465701, 70309080892463⟩)
    none))))

def block1221 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, -70368744177664, 0⟩)
    none)
    (.leaf 2 none
    none))

def block1222 : Tree :=
  .splitA block1220 block1221

def block1223 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, -3860738877592, 70262755798933⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 2 (some ⟨false, 0, 70368744177664⟩)
    none)))
    (.splitP
    (.leaf 2 (some ⟨false, -1098721529968, 70360166061068⟩)
    none)
    (.leaf 2 none
    none)))

def block1224 : Tree :=
  .splitB block1222 block1223

def block1225 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 none
    none)
    .prune)
    (.leaf 2 none
    none))
    (.splitA
    (.splitP
    (.leaf 2 none
    none)
    .prune)
    (.leaf 2 none
    none)))

def block1226 : Tree :=
  .splitP block1224 block1225

def block1227 : Tree :=
  .splitA block1219 block1226

def block1228 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1229 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 2 (some ⟨false, 0, 70368744177664⟩)
    none))
    (.splitP
    (.leaf 2 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 2 none
    none)))
    (.splitA
    (.leaf 2 (some ⟨false, 0, 70368744177664⟩)
    none)
    (.leaf 2 (some ⟨false, 0, 70368744177664⟩)
    none)))

def block1230 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 31132473351770, 63107283732884⟩)
    none)
    (.leaf 2 none
    none))
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 none
    none)))

def block1231 : Tree :=
  .splitP block1229 block1230

def block1232 : Tree :=
  .splitA block1228 block1231

def block1233 : Tree :=
  .splitB block1227 block1232

def block1234 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 none
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 none
    none))
    (.leaf 1 none
    none))
    (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 none
    none))
    (.leaf 1 none
    none)))

def block1235 : Tree :=
  .splitP block1233 block1234

def block1236 : Tree :=
  .splitA block1180 block1235

def block1237 : Tree :=
  .splitB block1177 block1236

def block1238 : Tree :=
  (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1239 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1240 : Tree :=
  (.splitA
    (.splitP
    (.leaf 4 (some ⟨true, 509140818814, 0⟩)
    none)
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))))

def block1241 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1242 : Tree :=
  .splitB block1240 block1241

def block1243 : Tree :=
  .splitP block1239 block1242

def block1244 : Tree :=
  .splitA block1238 block1243

def block1245 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1246 : Tree :=
  .splitB block1244 block1245

def block1247 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1248 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    .prune)
    (.leaf 4 (some ⟨true, 418224608167, 0⟩)
    none))
    (.leaf 4 none
    none)))

def block1249 : Tree :=
  (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1250 : Tree :=
  .splitB block1248 block1249

def block1251 : Tree :=
  (.splitB
    (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    .prune)
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune))

def block1252 : Tree :=
  .splitP block1250 block1251

def block1253 : Tree :=
  .splitA block1247 block1252

def block1254 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1255 : Tree :=
  .splitB block1253 block1254

def block1256 : Tree :=
  .splitP block1246 block1255

def block1257 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none)
    (.leaf 4 (some ⟨false, 0, -70368744177664⟩)
    none))
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none))
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.splitA
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 none
    none))))
    (.leaf 4 none
    none))

def block1258 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.leaf 4 (some ⟨true, 0, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 4 (some ⟨true, 443359644029, 0⟩)
    none)
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)))
    (.leaf 4 none
    none))

def block1259 : Tree :=
  .splitB block1257 block1258

def block1260 : Tree :=
  (.leaf 2 none
    none)

def block1261 : Tree :=
  .splitP block1259 block1260

def block1262 : Tree :=
  .prune

def block1263 : Tree :=
  .splitA block1261 block1262

def block1264 : Tree :=
  (.splitA
    (.splitP
    (.splitB
    (.splitA
    (.leaf 4 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 4 none
    none))
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 none
    none))
    .prune)

def block1265 : Tree :=
  .splitB block1263 block1264

def block1266 : Tree :=
  (.leaf 2 none
    none)

def block1267 : Tree :=
  .splitP block1265 block1266

def block1268 : Tree :=
  .splitA block1256 block1267

def block1269 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitP
    (.splitB
    (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.leaf 2 none
    none)))

def block1270 : Tree :=
  .splitB block1268 block1269

def block1271 : Tree :=
  (.splitP
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    (.splitB
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1272 : Tree :=
  (.splitP
    (.splitB
    (.splitA
    (.leaf 4 none
    none)
    .prune)
    (.splitA
    (.leaf 4 none
    none)
    .prune))
    .prune)

def block1273 : Tree :=
  .splitA block1271 block1272

def block1274 : Tree :=
  (.splitA
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))

def block1275 : Tree :=
  .splitB block1273 block1274

def block1276 : Tree :=
  (.splitB
    (.splitA
    (.leaf 2 none
    none)
    .prune)
    (.splitA
    (.leaf 2 none
    none)
    .prune))

def block1277 : Tree :=
  .splitP block1275 block1276

def block1278 : Tree :=
  .prune

def block1279 : Tree :=
  .splitA block1277 block1278

def block1280 : Tree :=
  (.splitA
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none))
    .prune)

def block1281 : Tree :=
  .splitB block1279 block1280

def block1282 : Tree :=
  .splitP block1270 block1281

def block1283 : Tree :=
  (.splitP
    .prune
    .prune)

def block1284 : Tree :=
  .splitA block1282 block1283

def block1285 : Tree :=
  (.splitB
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.splitP
    (.leaf 2 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 2 none
    none)))
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)))

def block1286 : Tree :=
  (.splitB
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune)
    (.splitA
    (.leaf 1 (some ⟨false, 70368744177664, 0⟩)
    none)
    .prune))

def block1287 : Tree :=
  .splitP block1285 block1286

def block1288 : Tree :=
  (.splitP
    .prune
    .prune)

def block1289 : Tree :=
  .splitA block1287 block1288

def block1290 : Tree :=
  .splitB block1284 block1289

def block1291 : Tree :=
  .splitP block1237 block1290

def block1292 : Tree :=
  .splitA block808 block1291

def certificate : Tree :=
  .splitB block791 block1292

end ProphetSeparation.SignCert.Checker
