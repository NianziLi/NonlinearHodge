import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarEquivalence
import ComplexFiberBundle.Geometry.HodgeVariation.TransportInFamilyQuotients

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  {H : Charts G Z η} {k : η} {c : κ → OpenPartialHomeomorph S ℂ}
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}


variable {a : ℂ} (ha : a ≠ 0)

theorem scaled_representatives {D : Parameter} {X V : D.Pts → Type*}
    [∀ t, TopologicalSpace (X t)] [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E (X t) G ι} {c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ}
    {q : ∀ t, stableClasses (A t) (c t) H k M}
    (h : represents (D := D) M A c H k q) :
    represents (D := D) M A c H k (fun t => scaleClass ha (q t)) := by
  obtain ⟨z,hz,f,hf,hw,hg⟩ := h
  let b : Frames D V κ Z := { f with coeff := fun i x w => a • f.coeff i x w }
  refine ⟨fun t => ⟨_,rescale_stable ha (z t).property⟩,fun t => ?_,b,hf,?_,hg⟩
  · exact congrArg (scaleClass ha) (hz t)
  · intro i x w h
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,l,hl,he⟩ := hw i x w h
    refine ⟨⟨h₁,h₂,h₃,?_⟩,fun y => a • l y,hl.mono (fun _ hy => hy.const_smul a),?_⟩
    · intro j hj
      obtain ⟨hr,ht⟩ := h₄ j hj
      refine ⟨hr,fun v => ⟨(ht v).1,?_⟩⟩
      simp only [rescale,smul_apply,b,(ht v).2,smul_comm a v]
    · filter_upwards [he] with y hy
      exact congrArg (fun v : Z => a • v) hy

def scaleFiber (ha : a ≠ 0) (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (k : η) : Marked.Fiber M A c H k ≃ Marked.Fiber M A c H k :=
  (scaleEquiv A c H k M ha).subtypeEquiv fun x => by
    constructor
    · intro hx
      exact scaled_representatives (D := Parameter.affine 0) ha (q := fun _ => x) hx
    · intro hx
      have h := scaled_representatives (D := Parameter.affine 0) (inv_ne_zero ha)
        (q := fun _ => scaleClass ha x) hx
      simp only [scaleClass_inv ha (inv_ne_zero ha) (inv_mul_cancel₀ ha)] at h
      exact h

theorem scaled_good (x : Marked.Fiber M A c H k) :
    Good M A c H k x ↔ Good M A c H k (scaleFiber ha M A c H k x) := by
  rw [good_iff,good_iff]
  exact regularEquiv (scaleFiber ha M A c H k)
    (fun D q h => scaled_representatives (D := D) ha (q := fun t => (q t).val) h)
    (fun D q h => scaled_representatives (D := D) (inv_ne_zero ha) (q := fun t => (q t).val) h) x

def scaleGood (ha : a ≠ 0) (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    (A : Atlas P E S G ι) (c : κ → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (k : η) : GoodFiber M A c H k ≃ GoodFiber M A c H k :=
  (scaleFiber ha M A c H k).subtypeEquiv (scaled_good ha)

theorem scaled_fiber_bihol :
    (∀ D q, fiberPlots M A c H k D q →
      fiberPlots M A c H k D (fun t => scaleGood ha M A c H k (q t))) ∧
    (∀ D q, fiberPlots M A c H k D q →
      fiberPlots M A c H k D (fun t => (scaleGood ha M A c H k).symm (q t))) := by
  constructor
  · intro D q hq
    refine quotientHol_chart (fixed_stable M A c H k) (scaleFiber ha M A c H k)
      (quotientHol_of_families _ (fun R s h => scaled_representatives (D := R) ha
        (q := fun t => (s t).val) h)) (q := fun t => (q t).val) hq ?_
    intro t
    exact (good_iff M A c H k _).mp (scaleGood ha M A c H k (q t)).property
  · intro D q hq
    refine quotientHol_chart (fixed_stable M A c H k) (scaleFiber ha M A c H k).symm
      (quotientHol_of_families _ (fun R s h => scaled_representatives (D := R) (inv_ne_zero ha)
        (q := fun t => (s t).val) h)) (q := fun t => (q t).val) hq ?_
    intro t
    exact (good_iff M A c H k _).mp ((scaleGood ha M A c H k).symm (q t)).property

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
