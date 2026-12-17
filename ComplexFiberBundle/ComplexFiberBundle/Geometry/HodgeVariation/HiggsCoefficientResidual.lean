import ComplexFiberBundle.Geometry.Energy.QuadraticInvariantFirstJet

noncomputable section
open Set Filter
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open Complex

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


abbrev Site (j : CurveAtlas X ι) := Σ i : ι, ↥(j.e i).target
abbrev smoothPairs (P : Principal C j Y) :=
  (forms P.adjoint star).prod (forms P.adjoint id)

theorem form_iff_mem {r : ℂ → ℂ} {v : Table ι L} :
    GlobalForm P r v ↔ v ∈ forms P.adjoint r := by
  constructor
  · intro h
    refine ⟨h.off,?_,fun i k x hi hk => (h.regular x).glue i k hi hk⟩
    intro i z hz l
    have he := (h.regular ((j.e i).symm z)).smooth i ((j.e i).map_target hz) l
    rwa [(j.e i).right_inv hz] at he
  · intro h
    refine ⟨h.1,fun x => ⟨?_,fun i k hi hk => h.2.2 i k x hi hk⟩⟩
    intro i hi
    exact h.2.1 i _ ((j.e i).map_source hi)

/-- In the normalization of the vertical tangent the operator increment
has coefficient β/(2i), while the Higgs increment is ψ. -/
def connection (P : Principal C j Y) (z : Site j) : smoothPairs P →ₗ[ℂ] L where
  toFun v := higgsFactor • v.val.1 z.1 z.2
  map_add' _ _ := smul_add _ _ _
  map_smul' c _ := smul_comm higgsFactor c _

def psi (P : Principal C j Y) (z : Site j) : smoothPairs P →ₗ[ℂ] L where
  toFun v := v.val.2 z.1 z.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dPsi_spec (v : smoothPairs P) (z : Site j) :
    DbarAt (v.val.2 z.1) z.2 (dvalue C.B (v.val.2 z.1) z.2) :=
  dvalue_spec C.B _ _ (v.property.2.2.1 _ _ z.2.property)

def dPsi (P : Principal C j Y) (z : Site j) : smoothPairs P →ₗ[ℂ] L where
  toFun v := dvalue C.B (v.val.2 z.1) z.2
  map_add' v w := bar_unique (dPsi_spec (v+w) z) ((dPsi_spec v z).add (dPsi_spec w z))
  map_smul' c v := bar_unique (dPsi_spec (c • v) z) ((dPsi_spec v z).scale c)

def linearPart (H : FixedPair P) : smoothPairs P →ₗ[ℂ] (Site j → L) where
  toFun v z := dPsi P z v + ⁅connection P z v,H.phi z.1 z.2⁆
  map_add' v w := by
    funext z
    simp only [map_add,add_lie,Pi.add_apply]
    abel
  map_smul' c v := by
    funext z
    simp only [map_smul, smul_lie, Pi.smul_apply,smul_add,RingHom.id_apply]

def quadraticPart (P : Principal C j Y) :
    smoothPairs P →ₗ[ℂ] smoothPairs P →ₗ[ℂ] (Site j → L) where
  toFun v :=
    { toFun := fun w z => ⁅connection P z v,psi P z w⁆
      map_add' := by
        intro w u
        funext z
        simp only [map_add,lie_add,Pi.add_apply]
      map_smul' := by
        intro c w
        funext z
        simp only [map_smul,lie_smul,Pi.smul_apply,RingHom.id_apply] }
  map_add' v w := by
    apply LinearMap.ext
    intro u
    funext z
    change ⁅connection P z (v+w),psi P z u⁆ = _ + _
    rw [map_add,add_lie]
    rfl
  map_smul' c v := by
    apply LinearMap.ext
    intro u
    funext z
    change ⁅connection P z (c • v),psi P z u⁆ = c • _
    rw [map_smul,smul_lie]
    rfl

/-- The kernel is exactly the complex of smooth infinitesimal cocycles
in the normalization used by the descended symplectic pairing. -/
theorem kernel_iff (H : FixedPair P) (v : smoothPairs P) :
    linearPart H v = 0 ↔ v.val ∈ cycles (asField H) := by
  have e (z : Site j) : linearPart H v z = 0 ↔
      dPsi P z v = higgsFactor • ⁅H.phi z.1 z.2,v.val.1 z.1 z.2⁆ := by
    change dPsi P z v + ⁅higgsFactor • v.val.1 z.1 z.2,H.phi z.1 z.2⁆ = 0 ↔ _
    rw [add_eq_zero_iff_eq_neg,flip_lie,lie_smul]
  constructor
  · intro h
    refine ⟨v.property.1,v.property.2,?_⟩
    intro i z hz
    have hd : DbarAt (v.val.2 i) z (dPsi P ⟨i,z,hz⟩ v) := dPsi_spec v ⟨i,z,hz⟩
    rw [(e ⟨i,z,hz⟩).mp (congrFun h _)] at hd
    exact hd
  · intro h
    funext z
    exact (e z).mpr (bar_unique (dPsi_spec v z) (h.2.2 z.1 z.2 z.2.property))

def residual (H : FixedPair P) (v : smoothPairs P) : Site j → L :=
  linearPart H v + quadraticPart P v v

theorem residual_expansion (H : FixedPair P) (v w : smoothPairs P) (t : ℂ) :
    residual H (v + t • w) = residual H v +
      t • (linearPart H w + quadraticPart P v w + quadraticPart P w v) +
      t^2 • quadraticPart P w w := by
  simp only [residual,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_add,smul_smul,pow_two]
  abel

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
end
