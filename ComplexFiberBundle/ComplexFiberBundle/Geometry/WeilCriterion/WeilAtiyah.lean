import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRemak
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCriterion
import Mathlib.LinearAlgebra.Trace

/-! # The Atiyah obstruction and its Serre tests in bundle frames

A one-cochain below maps source-frame vectors to target-frame vectors.
Its ordinary endomorphism matrix is obtained by composing on the right
with the inverse transition. With this convention the representative of
the obstruction is just the derivative of the transition.
-/

noncomputable section

open TopologicalSpace Topology Filter

open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : CurveFrames O J) (A : Bundle O V)

/-- Scalar Čech coboundary of holomorphic one-forms. -/
def ScalarExact (O : ι → Opens S) (J : ι → ι → S → ℂ →L[ℂ] ℂ)
    (z : ι → ι → S → ℂ → ℂ) : Prop :=
  ∃ b : ι → S → ℂ →L[ℂ] ℂ, (∀ i, MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] ℂ) (b i) (O i)) ∧
    ∀ i j s, s ∈ O i → s ∈ O j → ∀ v, z i j s v = b j s (J i j s v) - b i s v

/-- A holomorphic one-cocycle in the endomorphism bundle tensored
with the canonical bundle. -/
structure EndCocycle (e : CurveFrames O J) (A : Bundle O V) where
  form : ι → ι → S → ℂ →L[ℂ] V →L[ℂ] V
  hol (i j) : MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] V →L[ℂ] V) (form i j) (O i ∩ O j)
  closed (i j k : ι) (s : S) : s ∈ O i → s ∈ O j → s ∈ O k → ∀ v w,
    form i k s v w = A.T j k s (form i j s v w) + form j k s (J i j s v) (A.T i j s w)

variable {e A}

/-- The vanishing test for a class in H¹(End E ⊗ K). -/
def EndCocycle.Exact (z : EndCocycle e A) : Prop :=
  ∃ b : ι → S → ℂ →L[ℂ] V →L[ℂ] V,
    (∀ i, MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] V →L[ℂ] V) (b i) (O i)) ∧
    ∀ i j s, s ∈ O i → s ∈ O j → ∀ v w, b j s (J i j s v) (A.T i j s w) =
      A.T i j s (b i s v w) + z.form i j s v w

def EndCocycle.test (z : EndCocycle e A) (L : Hom A A) (i j : ι) (s : S) (v : ℂ) : ℂ :=
  LinearMap.trace ℂ V ((L.matrix j s).comp ((z.form i j s v).comp (A.T j i s))).toLinearMap

variable (e A)

/-- The nondegeneracy input from Serre duality. This quantifies over
all cocycles and makes no reference to connections or degree. -/
def SerreSeparation : Prop :=
  ∀ z : EndCocycle e A, (∀ L : Hom A A, ScalarExact O J (z.test L)) → z.Exact

private theorem D_overlap {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {i j : ι} (f : S → W)
    (hol : MDifferentiableOn IC 𝓘(ℂ,W) f (O i ∩ O j)) :
    MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] W) (e.D i f) (O i ∩ O j) := by
  letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  letI : CompleteSpace W := FiniteDimensional.complete ℂ W
  intro s hs
  have hi := e.mem hs.1
  have ht := (e.chart i).map_source hi
  have h := (e.chart i).continuousOn_symm.continuousAt ((e.chart i).open_target.mem_nhds ht)
  have ho := (O i).isOpen.inter (O j).isOpen
  have hm : (e.chart i).symm (e.chart i s) ∈ (O i ∩ O j : Set S) := by
    rw [(e.chart i).left_inv hi]
    exact hs
  have near : ∀ᶠ z in 𝓝 (e.chart i s), DifferentiableAt ℂ (f ∘ (e.chart i).symm) z := by
    filter_upwards [(e.chart i).open_target.mem_nhds ht, h (ho.mem_nhds hm)] with z hz hu
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hol.mdifferentiableAt (ho.mem_nhds hu)).comp z
        ((e.invHol i).mdifferentiableAt ((e.chart i).open_target.mem_nhds hz)))
  exact ((MultiComplexRegularity.differentiableAt_jacobian near).mdifferentiableAt.comp _
    ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hs.1))).mdifferentiableWithinAt

variable [FiniteDimensional ℂ V]

/-- Differentiating the actual transition law produces the obstruction. -/
def atiyah : EndCocycle e A where
  form i j := e.D i (A.T i j)
  hol i j := D_overlap e _ (A.hol i j)
  closed i j k s hi hj hk v w := by
    have hij := (A.hol i j).mdifferentiableAt
      (((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩)
    have hjk := (A.hol j k).mdifferentiableAt
      (((O j).isOpen.inter (O k).isOpen).mem_nhds ⟨hj,hk⟩)
    have hik := (A.hol i k).mdifferentiableAt
      (((O i).isOpen.inter (O k).isOpen).mem_nhds ⟨hi,hk⟩)
    have eq : A.T i k =ᶠ[𝓝 s] fun x => (A.T j k x).comp (A.T i j x) := by
      filter_upwards [(O i).isOpen.mem_nhds hi, (O j).isOpen.mem_nhds hj,
        (O k).isOpen.mem_nhds hk] with x h₁ h₂ h₃
      exact ContinuousLinearMap.ext (fun y => (A.cocycle i j k x h₁ h₂ h₃ y).symm)
    rw [e.D_change hi hj hjk, ← e.D_comp hi hjk hij, e.D_eq_mfderiv hi hik,
      e.D_eq_mfderiv hi (hjk.clm_comp hij), eq.mfderiv_eq (I := IC) (I' := 𝓘(ℂ,V →L[ℂ] V))]
    rfl

theorem forms_iff_atiyah_exact :
    Nonempty (Forms e A) ↔ (atiyah e A).Exact := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.coeff,a.hol,a.overlap⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨⟨b,hb,h⟩⟩

/-- The trace of a holomorphic connection splits the trace of its
obstruction cocycle. This direction needs no duality. -/
theorem trace_exact_of_forms (a : Forms e A) :
    ScalarExact O J (fun i j s v =>
      LinearMap.trace ℂ V ((e.D i (A.T i j) s v).comp (A.T j i s)).toLinearMap) := by
  let tr : (V →L[ℂ] V) →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  refine ⟨fun i s => tr.comp (a.coeff i s), ?_, ?_⟩
  · intro i s hs
    exact (mdifferentiableWithinAt_const (c := tr)).clm_comp (a.hol i s hs)
  intro i j s hi hj v
  let T := (A.T i j s).toLinearMap
  let U := (A.T j i s).toLinearMap
  let b := (a.coeff i s v).toLinearMap
  let c := (a.coeff j s (J i j s v)).toLinearMap
  let d := (e.D i (A.T i j) s v).toLinearMap
  have h : c * T = T * b + d := LinearMap.ext (a.overlap i j s hi hj v)
  have h₁ : T * U = 1 := LinearMap.ext fun w => (A.cocycle j i j s hj hi hj w).trans (A.refl j s hj w)
  have h₂ : U * T = 1 := LinearMap.ext fun w => (A.cocycle i j i s hi hj hi w).trans (A.refl i s hi w)
  have eq : d * U = c - T * (b * U) := by
    rw [show d = c * T - T * b from eq_sub_iff_add_eq'.mpr h.symm,
      sub_mul, mul_assoc, h₁, mul_one, mul_assoc]
  change LinearMap.trace ℂ V (d * U) = LinearMap.trace ℂ V c - LinearMap.trace ℂ V b
  rw [eq, map_sub, LinearMap.trace_mul_comm, mul_assoc, h₂, mul_one]

end NonlinearHodge.PaperGeometry.Weil.Remak
