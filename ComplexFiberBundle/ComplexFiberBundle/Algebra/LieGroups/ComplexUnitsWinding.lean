import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCoveringHom
import ComplexFiberBundle.Algebra.LieGroups.GroupCoverFromSection
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero

/-! # The fundamental group of the complex units via the exponential cover -/

noncomputable section

open Set Topology
open scoped Real

namespace NonlinearHodge.PaperGeometry.Weil

/-- The complex exponential as a homomorphism to the units. -/
def complexExponentialCover : Multiplicative ℂ →* ℂˣ :=
  Complex.expMonoidHom.toHomUnits

@[simp] theorem complexExponentialCover_val (z : Multiplicative ℂ) :
    (complexExponentialCover z : ℂ) = Complex.exp (Multiplicative.toAdd z) :=
  rfl

theorem complexExponentialCover_continuous : Continuous complexExponentialCover :=
  Units.isEmbedding_val₀.continuous_iff.mpr Complex.continuous_exp

theorem complexExponentialCover_surjective : Function.Surjective complexExponentialCover := by
  intro z
  refine ⟨Multiplicative.ofAdd (Complex.log (z : ℂ)), Units.ext ?_⟩
  exact Complex.exp_log z.ne_zero

/-- The kernel is discrete since the exponential is injective on its
open logarithm chart through zero. -/
instance complexExponentialCover_discreteKernel : DiscreteTopology complexExponentialCover.ker := by
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff]
  let e := Complex.expOpenPartialHomeomorph
  refine ⟨e.source,e.open_source,?_⟩
  ext z
  have zero_mem : (0 : ℂ) ∈ e.source := by
    change -(Real.pi) < (0 : ℂ).im ∧ (0 : ℂ).im < Real.pi
    simpa only [Complex.zero_im] using And.intro (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  constructor
  · intro h
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    change Multiplicative.toAdd z.val = 0
    apply e.injOn h zero_mem
    change Complex.exp (Multiplicative.toAdd z.val) = Complex.exp 0
    have hz : Complex.exp (Multiplicative.toAdd z.val) = 1 :=
      congrArg (fun w : ℂˣ => (w : ℂ)) (show complexExponentialCover z.val = 1 from z.property)
    rwa [Complex.exp_zero]
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    exact zero_mem

/-- The actual exponential map to the complex units is a covering.
Its local section through the identity is the principal logarithm. -/
theorem complexExponentialCover_covering : IsCoveringMap complexExponentialCover := by
  let O := (fun z : ℂˣ => (z : ℂ)) ⁻¹' Complex.slitPlane
  let s : ℂˣ → Multiplicative ℂ := fun z => Multiplicative.ofAdd (Complex.log (z : ℂ))
  have hO : IsOpen O := Complex.isOpen_slitPlane.preimage Units.continuous_val
  have h1 : (1 : ℂˣ) ∈ O := by
    change (1 : ℂ) ∈ Complex.slitPlane
    exact Or.inl (by norm_num)
  have hs : ContinuousOn s O :=
    Complex.expOpenPartialHomeomorph.continuousOn_invFun.comp Units.continuous_val.continuousOn
      (fun _ h => h)
  exact isCoveringMap_of_local_section complexExponentialCover complexExponentialCover_continuous
    complexExponentialCover_surjective hO h1 s hs fun z _ => Units.ext (Complex.exp_log z.ne_zero)

/-- The periods of the complex exponential, indexed by integers. -/
def complexExponentialPeriod : ℤ →+ Additive complexExponentialCover.ker where
  toFun n := Additive.ofMul ⟨Multiplicative.ofAdd ((n : ℂ) * (2 * Real.pi * Complex.I)),
    Units.ext (Complex.exp_int_mul_two_pi_mul_I n)⟩
  map_zero' := by
    apply Subtype.ext
    change ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = 0
    rw [Int.cast_zero,zero_mul]
  map_add' m n := by
    apply Subtype.ext
    change ((m + n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) + (n : ℂ) * (2 * Real.pi * Complex.I)
    rw [Int.cast_add,add_mul]

/-- The kernel of the complex exponential is an infinite cyclic group
with specified period `2πi`. -/
def complexExponentialPeriodEquiv : ℤ ≃+ Additive complexExponentialCover.ker :=
  AddEquiv.ofBijective complexExponentialPeriod ⟨by
    intro m n eq
    have h := congrArg (fun z : Additive complexExponentialCover.ker =>
      Multiplicative.toAdd z.toMul.val) eq
    change (m : ℂ) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) at h
    have hne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
    exact_mod_cast mul_right_cancel₀ hne h, by
    intro z
    have hz : Complex.exp (Multiplicative.toAdd z.toMul.val) = 1 :=
      congrArg (fun w : ℂˣ => (w : ℂ))
        (show complexExponentialCover z.toMul.val = 1 from z.toMul.property)
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hz
    refine ⟨n, Subtype.ext ?_⟩
    exact hn.symm⟩

/-- Integer winding identifies the actual based fundamental group of
the complex units with the integer periods of the exponential cover. -/
def complexUnitsWindingEquiv : Additive (FundamentalGroup ℂˣ (1 : ℂˣ)) ≃+ ℤ := by
  letI : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
  exact (MulEquiv.toAdditive (fundamentalGroupEquivCoverKernel complexExponentialCover
    complexExponentialCover_covering complexExponentialCover_surjective)).trans
      (complexExponentialPeriodEquiv.symm.trans (AddEquiv.neg ℤ))

attribute [local instance] Path.Homotopic.setoid

/-- A loop whose lift starts at zero and ends at the period `2πin`
has winding number `n`. This fixes the sign relative to the
inverse-endpoint convention of the fundamental group. -/
theorem complexUnitsWinding_fromPath (γ : Path (1 : ℂˣ) 1) (n : ℤ)
    (endpoint : (Suspension.coverEndpoint complexExponentialCover_covering γ
      ⟨1,complexExponentialCover.map_one⟩).val = (complexExponentialPeriod n).toMul.val) :
    complexUnitsWindingEquiv (Additive.ofMul
      (FundamentalGroup.fromPath (X := TopCat.of ℂˣ) (x := 1) ⟦γ⟧)) = n := by
  letI : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
  let e := fundamentalGroupEquivCoverKernel complexExponentialCover
    complexExponentialCover_covering complexExponentialCover_surjective
  have h : e (FundamentalGroup.fromPath (X := TopCat.of ℂˣ) (x := 1) ⟦γ⟧) =
      (complexExponentialPeriod n).toMul⁻¹ := Subtype.ext (by
    rw [show (e _).val = (Suspension.coverEndpoint complexExponentialCover_covering γ
      ⟨1,complexExponentialCover.map_one⟩).val⁻¹ from
      fundamentalGroupEquivCoverKernel_fromPath complexExponentialCover
        complexExponentialCover_covering complexExponentialCover_surjective γ,endpoint]
    rfl)
  change -complexExponentialPeriodEquiv.symm
    (Additive.ofMul (e (FundamentalGroup.fromPath (X := TopCat.of ℂˣ) (x := 1) ⟦γ⟧))) = n
  rw [h]
  have period : Additive.ofMul (complexExponentialPeriod n).toMul⁻¹ =
      complexExponentialPeriodEquiv (-n) := by
    rw [map_neg]
    rfl
  rw [period, complexExponentialPeriodEquiv.symm_apply_apply, neg_neg]

section Character

open CategoryTheory ContinuousMonoidHom

variable {U G : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [SimplyConnectedSpace U] [Group G] [TopologicalSpace G] [LocallyPathConnectedSpace G]
  (p : U →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (χ : G →ₜ* ℂˣ)

/-- The homomorphism on the actual fundamental groups induced by the
character, expressed through the two universal covers. -/
def characterOnFundamentalGroup : FundamentalGroup G (1 : G) →* FundamentalGroup ℂˣ (1 : ℂˣ) := by
  letI : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
  let ψ := liftCoveringHom p cover complexExponentialCover complexExponentialCover_covering χ
  exact fundamentalGroupHomOfCovers p cover onto complexExponentialCover
    complexExponentialCover_covering complexExponentialCover_surjective χ ψ.val ψ.property

theorem characterOnFundamentalGroup_fromPath (γ : Path (1 : G) 1) :
    characterOnFundamentalGroup p cover onto χ
      (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) ⟦γ⟧) =
    FundamentalGroup.fromPath (X := TopCat.of ℂˣ) (x := 1)
      ⟦(γ.map χ.continuous).cast (map_one χ).symm (map_one χ).symm⟧ := by
  letI : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
  let ψ := liftCoveringHom p cover complexExponentialCover complexExponentialCover_covering χ
  exact fundamentalGroupHomOfCovers_fromPath p cover onto complexExponentialCover
    complexExponentialCover_covering complexExponentialCover_surjective χ ψ.val ψ.property γ

/-- The integer-valued homomorphism `χ_*` of the numerical criterion. -/
def characterWindingHom : Additive (FundamentalGroup G (1 : G)) →+ ℤ :=
  complexUnitsWindingEquiv.toAddMonoidHom.comp
    (MonoidHom.toAdditive (characterOnFundamentalGroup p cover onto χ))

end Character
end NonlinearHodge.PaperGeometry.Weil
