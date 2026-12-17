import ComplexFiberBundle.Geometry.HodgeVariation.HodgeCentralFiber
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeMarkedTopology

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace Universal

variable {s : S} (N : MarkedNeighborhood A s)
    {E Z ι κ η Δ B : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (φ : ↥N.domain → B)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)




variable {Y : Δ → Type*}
    (χ : ∀ δ b, Marked.GoodFiber (ℂ × Z) (J δ b) (c b) K k ≃ Y δ)
    (Hₛ : Central N J c K k φ α ≃ FiberSpace L (curveCoordinates A) s)
    (M : ComplexBase ↥N.domain) (T : ComplexBase B)

/-- The smooth loci are charted, the relative Dolbeault projection
is a submersion, and the comparison has its known fixed-curve
regularity. The only joint differential data used to read a character
are the transverse foliations on the individual universal branches. -/
def HodgeData : Prop :=
  BranchFoliations J c K k T χ ∧
  VerticalReadout J c K k T (readCharacter N J c K k φ α χ Hₛ) ∧
  HolomorphicSections A (sourcePlots N J c K k φ α M) (sourceBase N J c K k φ α) ∧
  (∀ u : ↥N.domain, FixedRegular (sourceBase N J c K k φ α)
    (sourcePlots N J c K k φ α M) u.val
    (comparisonOn N J c K k φ α (readCharacter N J c K k φ α χ Hₛ) u)) ∧
  (∀ z, ∃ C : GeometricChart (sourcePlots N J c K k φ α M), z ∈ range C.c)

/-- Composition with the normalized de Rham product on the very
same open set. Its value in the central fiber is the specified map
on the actual preimage, including every topological type. -/
theorem marked_dolbeault_product
    [T2Space G] [ConnectedSpace G]
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hsemi : SemisimpleGroup G)
    (hM : ComplexBase.Hol M (Common.base A) (Subtype.val : ↥N.domain → S))
    (hφ : ComplexBase.Hol M T φ)
    (hd : HodgeData N J c K k φ α χ Hₛ M T) :
    letI := familyTopology (sourcePlots N J c K k φ α M)
    let h := readCharacter N J c K k φ α χ Hₛ
    ∃ P : Family N J c K k φ α ≃ₜ (↥N.domain × FiberSpace L (curveCoordinates A) s),
      (∀ z, (P z).1 = z.2.1) ∧
      (∀ x : Central N J c K k φ α, P x.val = (⟨s,N.mem⟩,Hₛ x)) ∧
      (∀ z, P z = (flatProduct N L).τ (localMap N J c K k φ α h z)) ∧
      (∀ z, (P z).2 = character J c K k h (toJoint N J c K k φ α z)) ∧
      SmoothInCharts (localMap N J c K k φ α h) (sourcePlots N J c K k φ α M) := by
  let _ := familyTopology (sourcePlots N J c K k φ α M)
  let h := readCharacter N J c K k φ α χ Hₛ
  obtain ⟨hp,hv,hs,hr,hD⟩ := hd
  have hχ : ProductReadout J c K k h T ∞ :=
    foliated_product_readout J c K k T χ _ _ hp hv
  obtain ⟨F,hF,_,hc,hg⟩ :=
    local_homeomorphism N J c K k φ α h M T genus hsemi hM hφ hχ hs hr hD
  obtain ⟨B,hB⟩ := marked_homeomorphism N L
  let P := F.trans B
  have he (z) : P z = (flatProduct N L).τ (F z) :=
    congrArg (fun E => E (F z)) hB
  refine ⟨P,fun z => congrArg Prod.fst ((he z).trans (hc z)),?_,?_,
    fun z => congrArg Prod.snd ((he z).trans (hc z)),hF ▸ hg⟩
  · intro x
    refine ((he x.val).trans (hc x.val)).trans ?_
    exact Prod.ext (Subtype.ext x.property) (character_center N J c K k φ α χ Hₛ x)
  intro z
  exact (he z).trans (congrArg (flatProduct N L).τ (congrArg (fun E => E z) hF))

/-- Read the product on the original marked curve. The equality
of differential classes follows from the actual curve marking.
The two sides use the same local comparison and the same de Rham
product, including its normalization at s. -/
theorem marked_hodge_product
    [T2Space G] [ConnectedSpace G]
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hsemi : SemisimpleGroup G)
    (hM : ComplexBase.Hol M (Common.base A) (Subtype.val : ↥N.domain → S))
    (hφ : ComplexBase.Hol M T φ)
    (hτ : ∀ (t : ↥N.domain) (x : FiberSpace L (curveCoordinates A) t.val)
        (y : FiberSpace L (curveCoordinates A) s),
        ((flatProduct N L).τ
          ⟨x.val,show x.val.val.1 ∈ N.domain by rw [x.property];exact t.property⟩).2 = y ↔
        flatValue x = pullClass (LieCharts.ofComplex e L) (α t).symm (flatValue y))
    (hd : HodgeData N J c K k φ α χ Hₛ M T) :
    letI := familyTopology (sourcePlots N J c K k φ α M)
    let h := readCharacter N J c K k φ α χ Hₛ
    ∃ P : Family N J c K k φ α ≃ₜ (↥N.domain × FiberSpace L (curveCoordinates A) s),
      (∀ z, (P z).1.val = sourceBase N J c K k φ α z) ∧
      (∀ x : Central N J c K k φ α, P x.val = (⟨s,N.mem⟩,Hₛ x)) ∧
      (∀ z, P z = (flatProduct N L).τ (localMap N J c K k φ α h z)) ∧
      (∀ z : Family N J c K k φ α, ∀ y : FiberSpace L (curveCoordinates A) z.2.1.val,
        y.val = (localMap N J c K k φ α h z).val ↔
          flatValue y = pullClass (LieCharts.ofComplex e L) (α z.2.1).symm (flatValue (P z).2)) ∧
      SmoothInCharts (localMap N J c K k φ α h) (sourcePlots N J c K k φ α M) := by
  let _ := familyTopology (sourcePlots N J c K k φ α M)
  let h := readCharacter N J c K k φ α χ Hₛ
  obtain ⟨P,hp,hc,he,_,hs⟩ :=
    marked_dolbeault_product N J c K k φ α χ Hₛ M T genus hsemi hM hφ hd
  refine ⟨P,fun z => congrArg Subtype.val (hp z),hc,he,?_,hs⟩
  intro z y
  let u := z.2.1
  let x : Part L A N.domain := ⟨y.val,by rw [y.property];exact u.property⟩
  have hb : ((flatProduct N L).τ x).1 = (P z).1 :=
    ((Subtype.ext (((flatProduct N L).base_eq x).trans y.property)) : _ = u).trans (hp z).symm
  rw [← hτ u y (P z).2]
  constructor
  · intro hy
    have e : x = localMap N J c K k φ α h z := Subtype.ext hy
    exact congrArg Prod.snd ((congrArg (flatProduct N L).τ e).trans (he z).symm)
  intro hy
  have e : x = localMap N J c K k φ α h z :=
    (flatProduct N L).τ.injective ((Prod.ext hb hy).trans (he z))
  exact congrArg (fun a : Part L A N.domain => a.val) e
end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
