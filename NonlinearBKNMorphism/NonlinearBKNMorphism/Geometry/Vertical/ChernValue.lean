import NonlinearBKNMorphism.Geometry.Vertical.MetricAlong
import NonlinearBKNMorphism.Geometry.Vertical.IntegrableVertical

/-!
# Chern identification of the vertical connection

In a holomorphic frame, the (1,0) derivative paired with a constant
frame vector is the (1,0) derivative of the pairing. Together with
componentwise (0,1) differentiation this determines the entire
connection, on X itself and along holomorphic maps.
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

namespace NonlinearBKNMorphism.Vertical.Native
open HarmonicMetric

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

local notation "IX" => 𝓘(ℝ,B × E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open VectorField Coupling Coupling.Global Graphs.Hamiltonian Graphs.ComplexCoordinates
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner


open Complex Graphs NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault

local instance realBaseChern : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

omit [FiniteDimensional ℝ E] in
theorem chern_algebra
    (h : Hermitian E (ContinuousLinearMap.lsmul ℝ ℂ (E := E) I).toLinearMap)
    {u v c d l m : E} (a b : E) (ht : splitC false u v = 0)
    (ha : splitC false c d = splitC false l m) :
    h.form a c = splitC true (h.form u b + h.form a c) (h.form v b + h.form a d) +
      h.form a (splitC false l m) := by
  have hl (x y : E) : h.form x (I • y) = I * h.form x y := h.linear_I _ _
  have huv : v = I • u := by
    have hm : u + I • v = 0 :=
      (smul_eq_zero.mp (show (2:ℂ)⁻¹ • (u + I • v) = 0 from ht)).resolve_left (by norm_num)
    have hs := congrArg (I • ·) hm
    rw [smul_add,smul_smul,I_mul_I,neg_one_smul,smul_zero,← sub_eq_add_neg] at hs
    exact (sub_eq_zero.mp hs).symm
  have hv : h.form v b = -I * h.form u b := by
    rw [huv,h.symm (I • u) b,hl,star_mul,show star I = -I from Complex.conj_I,← h.symm u b,mul_comm]
  have hcv (w : E) : (2 : ℂ)⁻¹ • w = (2 : ℝ)⁻¹ • w := by
    simpa using IsScalarTower.algebraMap_smul ℂ ((2 : ℝ)⁻¹) w
  rw [← ha,hv]
  change h.form a c = (2 : ℂ)⁻¹ * ((h.form u b + h.form a c) -
    I * (-I * h.form u b + h.form a d)) + h.form a ((2 : ℂ)⁻¹ • (c + I • d))
  rw [hcv,map_smul,map_add,hl,Complex.real_smul]
  push_cast
  rw [mul_add,← mul_assoc I (-I),mul_neg,I_mul_I]
  ring

variable (C : ProductChart P E) (H : RealConnection B E P.f)
    (g : FiberwiseKahlerMetric P) (A : AlmostConnection P) (D : QuotientDbar P)

theorem pairing_injective {x : X} (h : x ∈ C.c.source) {u v : P.T10 x}
    (he : ∀ a : E, hermitian g x (C.constant a x) u = hermitian g x (C.constant a x) v) :
    u = v := by
  apply (C.frame h).injective
  apply sub_eq_zero.mp
  by_contra hn
  let a := C.frame h u - C.frame h v
  have e := he a
  rw [← form_frame C g h,← form_frame C g h,C.frame_constant h] at e
  have hp := (MetricChart.hermitian C g (C.c.map_source h)).pos a hn
  change 0 < (form C g (C.c x) a (C.frame h u - C.frame h v)).re at hp
  rw [map_sub,e,sub_self] at hp
  exact lt_irrefl 0 hp

universe m n
variable {T : Type m} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {M : Type n} [TopologicalSpace M] [ChartedSpace T M]
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IT" => 𝓘(ℝ,T)
local notation "IE" => 𝓘(ℝ,E)

/-- Formula for the Chern derivative in a holomorphic trivialization,
testing against each constant frame vector. -/
def ChernValue (s : M) (v q : T) (w : P.T10 (f s)) : Prop :=
  ∀ a : E, let h := fun t => hermitian g (f t) (C.constant a (f t)) (σ t)
           hermitian g (f s) (C.constant a (f s)) w =
             splitC true (mder h s v) (mder h s q) +
               form C g (C.c (f s)) a
                 (splitC false (mder (components C f σ) s v) (mder (components C f σ) s q))

theorem chern_unique (h : f s ∈ C.c.source) {v q : T} {w w' : P.T10 (f s)}
    (hw : ChernValue C g f σ s v q w) (hw' : ChernValue C g f σ s v q w') : w = w' :=
  pairing_injective C g h fun a => (hw a).trans (hw' a).symm

theorem constant_components (h : f s ∈ C.c.source) (hf : MDifferentiableAt IT IX f s) (a : E) :
    MDifferentiableAt IT IE (components C f (fun t => C.constant a (f t))) s ∧
    ∀ v : T, mder (components C f (fun t => C.constant a (f t))) s v = 0 := by
  have he : components C f (fun t => C.constant a (f t)) =ᶠ[𝓝 s] fun _ => a := by
    filter_upwards [hf.continuousAt.eventually (C.c.open_source.mem_nhds h)] with t ht
    exact C.frame_constant ht a
  refine ⟨mdifferentiableAt_const.congr_of_eventuallyEq he, fun v => ?_⟩
  unfold mder
  rw [he.mfderiv_eq,mfderiv_const]
  rfl


namespace FiberConnection

variable (L : FiberConnection P E)

/-- The actual derivative obeys the Chern formula. The chart need not
be one of those used to present the family of fiber connections. -/
theorem chern_value (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hp : PreservesFiberForm g H) (hm : L.FiberMetric g) (hL : L.FiberDolbeault)
    (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (i : X)
    (h : f s ∈ (R.atPoint i).e.source)
    (hf : MDifferentiableAt IT IX f s)
    (hσ : MDifferentiableAt IT IE (components (R.product hR i) f σ) s)
    {v q : T} (hq : mfderiv IT IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IT IX f s v)) :
    ChernValue (R.product hR i) g f σ s v q (L.covariant A D f σ s v) := by
  intro a
  let c := R.product hR i
  let x := f s
  let τ := fun t => c.constant a (f t)
  let r := fun t => hermitian g (f t) (τ t) (σ t)
  let u (b : T) := c.frame h (L.covariant A D f τ s b)
  let w (b : T) := c.frame h (L.covariant A D f σ s b)
  let l (b : T) := mder (components c f σ) s b
  let b := c.frame h (σ s)
  let k := MetricChart.hermitian c g (c.c.map_source h)
  have ht := constant_components c f h hf a
  have hs := L.mem x
  have dt := (derivative_change c (L.chart x) f τ h hs hf ht.1).1
  have ds := (derivative_change c (L.chart x) f σ h hs hf hσ).1
  have eq (j : T) : mder r s j = k.form (u j) b + k.form a (w j) := by
    have e := L.metric_along H g A D f τ σ ha hd hp hm x hs hf dt ds j
    rw [← form_frame c g h,← form_frame c g h] at e
    have ev : c.frame h (τ s) = a := c.frame_constant h a
    rw [ev] at e
    exact e
  have et : splitC false (u v) (u q) = 0 := by
    have e := L.anti_holomorphic A D f τ R hR hL i h hf ht.1 hq
    unfold anti at e
    rw [map_smul,map_add,map_smul] at e
    change splitC false (u v) (u q) =
      splitC false (mder (components c f τ) s v) (mder (components c f τ) s q) at e
    rw [e,ht.2,ht.2]
    simp [splitC,coeff01]
  have ew : splitC false (w v) (w q) = splitC false (l v) (l q) := by
    have e := L.anti_holomorphic A D f σ R hR hL i h hf hσ hq
    unfold anti at e
    rw [map_smul,map_add,map_smul] at e
    exact e
  change hermitian g x (c.constant a x) _ =
    splitC true (mder r s v) (mder r s q) + form c g (c.c x) a (splitC false (l v) (l q))
  rw [← form_frame c g h,c.frame_constant h,eq,eq]
  exact chern_algebra k a b et ew


/-- Propositions 2.18 and 2.21. The bracket condition constructs the
holomorphic atlas. In that one atlas the Chern equations characterize
the actual ambient derivative and every holomorphic pullback. -/
theorem integrable_chern (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hp : PreservesFiberForm g H) (hm : L.FiberMetric g) (hL : L.FiberDolbeault)
    (hD : BracketClosed B E (antiPlane P D)) :
    ∃ R : BaseCover (dolbeaultJ P D), ∃ hR : R.toCover.Smooth,
      (∀ i x, x ∈ (R.atPoint i).e.source → ∀ τ : ∀ x, P.T10 x,
        MDifferentiableAt IX IE (components (R.product hR i) id τ) x →
        ∀ (v : B × E) (w : P.T10 x),
          ChernValue (T := B × E) (R.product hR i) g id τ x v ((dolbeaultJ P D).J x v) w ↔
          w = L.covariant (E := B × E) A D id τ x v) ∧
      ∀ u : SmoothSection B E P.f, (∀ s, dbar P u D s = 0) →
        ∀ i s, u.map s ∈ (R.atPoint i).e.source → ∀ τ : ∀ x, P.T10 (u.map x),
        MDifferentiableAt IB IE (components (R.product hR i) u.map τ) s →
        ∀ (v : B) (w : P.T10 (u.map s)),
          ChernValue (R.product hR i) g u.map τ s v (I • v) w ↔
          w = L.covariant A D u.map τ s v := by
  obtain ⟨R,hR⟩ := DolbeaultModel.base_atlas P D hD
  refine ⟨R,hR,?_,?_⟩
  · intro i x hx τ hτ v w
    have hq : mfderiv IX IX (id : X → X) x ((dolbeaultJ P D).J x v) =
        (dolbeaultJ P D).J x (mfderiv IX IX (id : X → X) x v) := by
      rw [mfderiv_id]
      rfl
    have e := L.chern_value H g A D id τ ha hd hp hm hL R hR i hx mdifferentiableAt_id hτ hq
    exact ⟨fun h => chern_unique (R.product hR i) g id τ hx h e, fun h => h.symm ▸ e⟩
  · intro u hu i s hs τ hτ v w
    have e := L.chern_value H g A D u.map τ ha hd hp hm hL R hR i hs
      ((u.smooth s).mdifferentiableAt (by simp)) hτ ((dbar_zero_iff_commutes P u D).mp hu s v)
    exact ⟨fun h => chern_unique (R.product hR i) g u.map τ hs h e, fun h => h.symm ▸ e⟩

end FiberConnection

end NonlinearBKNMorphism.Vertical.Native
