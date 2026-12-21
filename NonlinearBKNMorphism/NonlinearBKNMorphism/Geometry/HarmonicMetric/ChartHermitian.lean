import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoLinearization
import NonlinearBKNMorphism.Geometry.Graphs.Unitary

/-!
# The relative Hermitian form in arbitrary fiber-holomorphic charts

The metric is only assumed smooth in smooth product trivializations
with the given typical fiber. The coordinate formula below uses the
vertical part of the actual differential of an inverse adapted chart.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner
local notation "IX" => 𝓘(ℝ,B × E)
local notation "IE" => 𝓘(ℝ,E)

namespace MetricChart

variable (C : ProductChart P E) (g : FiberwiseKahlerMetric P) {y : B × E}

/-- Inverse of the vertical coordinate differential. -/
def back (hy : y ∈ C.c.target) : E →ₗ[ℝ] verticalSpace B E P.f (C.c.symm y) where
  toFun v := ⟨C.back y v, C.back_vertical hy v⟩
  map_add' a b := by
    apply Subtype.ext
    change C.back y (a+b) = C.back y a + C.back y b
    unfold ProductChart.back
    rw [show ((0:B),a+b) = (0,a) + (0,b) by simp]
    exact map_add (mfderiv IX IX C.c.symm y) ((0:B),a) ((0:B),b)
  map_smul' r a := by
    apply Subtype.ext
    change C.back y (r • a) = r • C.back y a
    unfold ProductChart.back
    rw [show ((0:B),r • a) = r • ((0:B),a) by simp]
    exact map_smul (mfderiv IX IX C.c.symm y) r ((0:B),a)

theorem back_complex (hy : y ∈ C.c.target) (v : E) :
    back C hy (Complex.I • v) = P.J (C.c.symm y) (back C hy v) :=
  Subtype.ext (C.back_complex hy v)

theorem back_injective (hy : y ∈ C.c.target) : Function.Injective (back C hy) := by
  intro a b h
  rw [← C.back_fiber hy a, ← C.back_fiber hy b]
  exact congrArg (fiberComponentD B E C.g (C.c.symm y)) (congrArg Subtype.val h)

/-- The relative two-form on the model fiber, extended arbitrarily by
zero off the target of the chart. -/
def omega (y : B × E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  classical
  exact if hy : y ∈ C.c.target then
    (g.omegaRel.form (C.c.symm y)).compl₁₂ (back C hy) (back C hy) else 0

theorem omega_eq (hy : y ∈ C.c.target) (v w : E) :
    omega C g y v w = g.omegaRel.form (C.c.symm y) (back C hy v) (back C hy w) := by
  classical
  simp [omega,hy]

theorem alternating (hy : y ∈ C.c.target) (v w : E) :
    omega C g y v w = -omega C g y w v := by
  have h (a : E) : omega C g y a a = 0 :=
    (omega_eq C g hy a a).trans (g.omegaRel.alternating _ _)
  have e := h (w+v)
  simpa only [map_add,LinearMap.add_apply,h,zero_add,add_zero,← eq_neg_iff_add_eq_zero]
    using e

theorem invariant (hy : y ∈ C.c.target) (v w : E) :
    omega C g y (Complex.I • v) (Complex.I • w) = omega C g y v w := by
  rw [omega_eq C g hy,omega_eq C g hy,back_complex,back_complex,g.omegaRel.invariant]

/-- Complex pairing, with complex linearity in the second argument. -/
def pairing (y : B × E) (v w : E) : ℂ :=
  ⟨omega C g y v (Complex.I • w),omega C g y v w⟩

def hermitian (hy : y ∈ C.c.target) :
    Graphs.Hermitian E (ContinuousLinearMap.lsmul ℝ ℂ (E := E) Complex.I).toLinearMap := by
  let W := omega C g y
  refine {
    form := LinearMap.mk₂ ℝ (pairing C g y)
      (by intros; apply Complex.ext <;> simp [pairing])
      (by intros; apply Complex.ext <;> simp [pairing])
      (by intros; apply Complex.ext <;> simp [pairing,smul_add])
      (by intros; apply Complex.ext <;> simp [pairing,smul_comm Complex.I (_ : ℝ)])
    linear_I := ?_
    symm := ?_
    pos := ?_ }
  · intro a b
    change (⟨W a (Complex.I • Complex.I • b),W a (Complex.I • b)⟩ : ℂ) =
      Complex.I * ⟨W a (Complex.I • b),W a b⟩
    apply Complex.ext <;> simp [smul_smul]
  · intro a b
    have hs : omega C g y a (Complex.I • b) = omega C g y b (Complex.I • a) := by
      rw [← invariant C g hy,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
        alternating C g hy,neg_neg]
    have ha := alternating C g hy a b
    apply Complex.ext <;> simp [pairing,hs,ha]
  · intro a ha
    change 0 < omega C g y a (Complex.I • a)
    rw [omega_eq C g hy,back_complex]
    exact (g.kahler (P.f (C.c.symm y)) ⟨C.c.symm y,rfl⟩).1 _ fun h =>
      ha (back_injective C hy (h.trans (map_zero _).symm))

theorem form_eq (hy : y ∈ C.c.target) (v w : E) :
    (hermitian C g hy).form v w = pairing C g y v w := rfl

/-- Smoothness of the coefficients is independent of the particular
adapted chart and permits base derivatives in addition to fiber derivatives. -/
theorem omega_smooth (hy : y ∈ C.c.target) (v w : E) :
    ContDiffAt ℝ ∞ (fun z => omega C g z v w) y := by
  let x := C.c.symm y
  let s := P.f x
  obtain ⟨U,e,hU,he⟩ := P.locallyTrivial s
  let b := (e x).2
  let d := e.trans ((chartAt B s).prod (chartAt E b))
  have hx : x ∈ e.source := by rw [he.source_eq]; exact hU
  have h : x ∈ d.source := by
    refine ⟨hx, ?_, mem_chart_source E b⟩
    change (e x).1 ∈ (chartAt B s).source
    rw [he.over_base _ hx]
    exact mem_chart_source B s
  have hf : ContMDiffOn IX IX ∞ d d.source := he.forward_smooth s b
  let k := fun x : X => (chartAt E b) (e x).2
  have hk (q : X) (hq : q ∈ d.source) : ContMDiffAt IX IE ∞ k q :=
    (ContinuousLinearMap.snd ℝ B E).contMDiff.contMDiffAt.comp _
      (hf.contMDiffAt (d.open_source.mem_nhds hq))
  obtain ⟨A,hA⟩ := g.omegaRel.smooth U e he s b
  have h₀ : ContDiffAt ℝ ∞ A (d x) := by
    change ContDiffAt ℝ ∞ A ((chartAt B s) (e x).1,k x)
    rw [he.over_base x hx]
    exact (hA x hU (mem_chart_source B s) (mem_chart_source E b)).1
  have hd : ContDiffAt ℝ ∞ (d ∘ C.c.symm) y :=
    contMDiffAt_iff_contDiffAt.mp
      ((hf.contMDiffAt (d.open_source.mem_nhds h)).comp _ (C.invAt hy))
  have dk := contMDiffAt_iff_contDiffAt.mp ((hk x h).comp _ (C.invAt hy))
  have ds (a : E) : ContDiffAt ℝ ∞
      (fun z => fderiv ℝ (k ∘ C.c.symm) z (0,a)) y :=
    (dk.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have df := ((h₀.comp y hd).clm_apply (ds v)).clm_apply (ds w)
  apply df.congr_of_eventuallyEq
  filter_upwards [C.c.open_target.mem_nhds hy,
    (C.invAt hy).continuousAt.preimage_mem_nhds (d.open_source.mem_nhds h)] with z hz hz'
  let p := C.c.symm z
  have hm : p ∈ d.source := hz'
  have hs : P.f p ∈ U := by rw [← Set.mem_preimage, ← he.source_eq]; exact hm.1
  have hs' : P.f p ∈ (chartAt B s).source := by rw [← he.over_base _ hm.1]; exact hm.2.1
  have de := mfderiv_comp z ((hk p hm).mdifferentiableAt (by simp))
    ((C.invAt hz).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at de
  have ei (a : E) : fderiv ℝ (k ∘ C.c.symm) z (0,a) = mfderiv IX IE k p (back C hz a).val :=
    DFunLike.congr_fun de (0,a)
  change omega C g z v w = A ((chartAt B s) (e p).1,k p)
    (fderiv ℝ (k ∘ C.c.symm) z (0,v)) (fderiv ℝ (k ∘ C.c.symm) z (0,w))
  rw [omega_eq C g hz,he.over_base p hm.1,ei,ei]
  exact (hA p hs hs' hm.2.2).2 _ _

theorem pairing_smooth (hy : y ∈ C.c.target) (v w : E) :
    ContDiffAt ℝ ∞ (fun z => pairing C g z v w) y := by
  let m : ℝ × ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun p => ⟨p.1,p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := by intros; apply Complex.ext <;> simp }
  exact m.toContinuousLinearMap.contDiff.contDiffAt.comp y
    ((omega_smooth C g hy v (Complex.I • w)).prodMk (omega_smooth C g hy v w))

end MetricChart
end NonlinearBKNMorphism.HarmonicMetric
