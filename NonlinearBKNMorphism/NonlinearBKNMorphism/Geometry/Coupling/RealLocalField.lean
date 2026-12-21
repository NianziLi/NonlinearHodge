import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi
import NonlinearBKNMorphism.Geometry.Coupling.LocalExtension

/-!
# Localization of admissible families for a fiber comoment

Multiplying by a scalar cutoff from the base preserves the domain
on each fiber. It also makes the extension agree with the original
field on an open neighborhood of the entire fiber. Thus comoment
values and brackets can both be compared on the required fibers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.FiberComoment

open Filter Set VectorField
open scoped Manifold ContDiff Topology

universe u v w z

section Real

variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S] {f : X → S}
    (M : FiberComoment B V f) {s : S} {x : X}
    {A A' U U' : (y : X) → TangentSpace 𝓘(ℝ,B × V) y}

/-- Equality on the whole fiber suffices for equality of comoment values. -/
theorem value_congr (he : along f A (f x) = along f A' (f x)) :
    M.value A x = M.value A' x := by
  classical
  unfold value
  simp only [he]

omit [TopologicalSpace S] [ChartedSpace B S] in
theorem along_congr (he : ∀ y, f y = s → A y = A' y) :
    along f A s = along f A' s :=
  funext fun y => he y.val y.property

omit [ChartedSpace B S] in
theorem field_eventuallyEq (hf : Continuous f)
    (he : ∀ᶠ t in 𝓝 (f x), ∀ y, f y = t → A y = A' y) : A =ᶠ[𝓝 x] A' :=
  (hf.continuousAt.eventually he).mono fun y hy => hy y rfl

theorem value_eventuallyEq (hf : Continuous f)
    (he : ∀ᶠ t in 𝓝 (f x), ∀ y, f y = t → A y = A' y) :
    M.value A =ᶠ[𝓝 x] M.value A' :=
  (hf.continuousAt.eventually he).mono fun _ hy => M.value_congr (along_congr hy)

omit [ChartedSpace B S] in
/-- Equality on nearby fibers gives equality of the restricted brackets. -/
theorem along_mlieBracket_congr (hf : Continuous f)
    (hu : ∀ᶠ t in 𝓝 s, ∀ y, f y = t → U y = U' y)
    (ha : ∀ᶠ t in 𝓝 s, ∀ y, f y = t → A y = A' y) :
    along f (mlieBracket 𝓘(ℝ,B × V) U A) s =
      along f (mlieBracket 𝓘(ℝ,B × V) U' A') s := by
  apply along_congr
  intro y hy
  subst s
  exact (field_eventuallyEq hf hu).mlieBracket_vectorField_eq (field_eventuallyEq hf ha)

omit [ChartedSpace B S] in
theorem along_mlieBracket_congr_right (hf : Continuous f)
    (U : (y : X) → TangentSpace 𝓘(ℝ,B × V) y)
    (ha : ∀ᶠ t in 𝓝 s, ∀ y, f y = t → A y = A' y) :
    along f (mlieBracket 𝓘(ℝ,B × V) U A) s =
      along f (mlieBracket 𝓘(ℝ,B × V) U A') s :=
  along_mlieBracket_congr hf (Eventually.of_forall fun _ _ _ => rfl) ha

variable [IsManifold 𝓘(ℝ,B × V) ∞ X]

/-- A germ of smooth vector fields in the domain of the comoment,
defined on all fibers over some neighborhood of the base point. -/
def AdmissibleAt (A : (y : X) → TangentSpace 𝓘(ℝ,B × V) y) (s : S) : Prop :=
  ∀ᶠ t in 𝓝 s, ∀ x, f x = t →
    ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,A y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x ∧
    along f A t ∈ M.space t

theorem Admissible.at_of_mem {M : FiberComoment B V f} {r : S}
    (ha : M.Admissible A r) (hs : s ∈ (chartAt B r).source) : M.AdmissibleAt A s := by
  filter_upwards [(chartAt B r).open_source.eventually_mem hs] with t ht
  intro x hx
  subst t
  exact ha x ht

variable [FiniteDimensional ℝ B] [T2Space S] [IsManifold 𝓘(ℝ,B) ∞ S]

/-- Extend a germ of admissible fields by a cutoff. The same extension
works over every chart of the base. -/
theorem extend_at_of_smooth (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (ha : M.AdmissibleAt A s) :
    ∃ A', M.Admissible A' s ∧ ∀ᶠ t in 𝓝 s, ∀ x, f x = t → A x = A' x := by
  obtain ⟨a, _, hsupport⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ,B)) s).mem_iff.mp ha
  let Z : (y : X) → TangentSpace 𝓘(ℝ,B × V) y := fun y => a (f y) • A y
  have restrict (t : S) : along f Z t = a t • along f A t := by
    funext y
    change a (f y.val) • (A y.val : B × V) = a t • (A y.val : B × V)
    rw [y.property]
  refine ⟨Z, ?_, ?_⟩
  · intro x _
    by_cases hx : f x ∈ tsupport a
    · have hs := hsupport hx x rfl
      refine ⟨(a.contMDiffAt.comp x (hf x)).smul_section hs.1,?_⟩
      rw [restrict]
      exact (M.space _).smul_mem _ hs.2
    · have hz := notMem_tsupport_iff_eventuallyEq.mp hx
      constructor
      · have hzero : ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
            (fun y => (⟨y,0⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x :=
          Bundle.contMDiff_zeroSection ℝ (fun y : X => TangentSpace 𝓘(ℝ,B × V) y) x
        apply hzero.congr_of_eventuallyEq
        filter_upwards [hz.comp_tendsto (hf.continuous.continuousAt (x := x))] with y hy
        simp only [Z, show a (f y) = 0 from hy, zero_smul]
      · rw [restrict,show a (f x) = 0 from hz.eq_of_nhds,zero_smul]
        exact (M.space _).zero_mem
  · filter_upwards [a.eventuallyEq_one] with t ht
    intro x hx
    unfold Z
    rw [hx,show a t = 1 from ht,one_smul]

end Real

open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}

theorem extend_at (M : FiberComoment B V P.f)
    {A : (y : X) → TangentSpace 𝓘(ℝ,B × V) y} {s : S}
    (ha : M.AdmissibleAt A s) :
    ∃ A', M.Admissible A' s ∧ ∀ᶠ t in 𝓝 s, ∀ x, P.f x = t → A x = A' x := by
  let : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  exact M.extend_at_of_smooth P.smooth ha

end NonlinearBKNMorphism.Coupling.Global.FiberComoment
