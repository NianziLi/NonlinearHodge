import NonlinearBKNMorphism.Geometry.Vertical.FiberChernSymbol

/-!
# Transformation of the metric-induced fiber Chern coefficients

Differentiate the Gram identity along the fibers. Both sides give
metric connections with zero (0,1) matrix. Applying the identity in
directions w and Iw separates the two slots, hence gives the full
Christoffel law without torsion assumptions.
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


open Complex Graphs

namespace FiberChern
variable (C C' : ProductChart P E) (g : FiberwiseKahlerMetric P) {x : X}

abbrev frameD (z : B × E) := verticalD (C.transition C') z

def derivativeFrame (a : E) (z : B × E) := fderiv ℝ (C.transition C') z (0,a)

theorem derivativeFrame_smooth (h : x ∈ C.c.source) (h' : x ∈ C'.c.source) (a : E) :
    DifferentiableAt ℝ (derivativeFrame C C' a) (C.c x) ∧ ∀ Z,
      fderiv ℝ (derivativeFrame C C' a) (C.c x) Z =
        fderiv ℝ (fderiv ℝ (C.transition C')) (C.c x) Z (0,a) := by
  have hd := ((C.transition_smooth C' h h').fderiv_right (m := 1)
    (by simp)).differentiableAt one_ne_zero
  have d := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0:B),a) (C.c x))
  refine ⟨d.differentiableAt,fun Z => ?_⟩
  have he : fderiv ℝ (derivativeFrame C C' a) (C.c x) = _ := d.fderiv
  rw [he]
  simp

theorem form_overlap (h : x ∈ C.c.source) (h' : x ∈ C'.c.source) (a b : E) :
    form C g (C.c x) a b = form C' g (C'.c x) (frameD C C' (C.c x) a) (frameD C C' (C.c x) b) := by
  obtain ⟨v,rfl⟩ := (C.frame h).surjective a
  obtain ⟨w,rfl⟩ := (C.frame h).surjective b
  unfold frameD
  rw [← C.frame_change C' h h',← C.frame_change C' h h',form_frame C g h,form_frame C' g h']

theorem form_germ (h : x ∈ C.c.source) (h' : x ∈ C'.c.source) (a b : E) :
    (fun z => form C g z a b) =ᶠ[𝓝 (C.c x)]
      fun z => form C' g (exchange C C' z) (derivativeFrame C C' a z) (derivativeFrame C C' b z) := by
  have ht := C.c.map_source h
  have ht' : C.c.symm (C.c x) ∈ C'.c.source := by rwa [C.c.left_inv h]
  filter_upwards [C.c.open_target.eventually_mem ht,
    (C.invAt ht).continuousAt.eventually (C'.c.open_source.eventually_mem ht')] with z hz hz'
  have e := form_overlap C C' g (C.c.map_target hz) hz' a b
  rw [← exchange_chart C C' (C.c.map_target hz) hz',C.c.right_inv hz] at e
  have hv (w : E) : derivativeFrame C C' w z = frameD C C' z w :=
    vertical_eq (C.rel_transition C' hz hz') w
  rw [hv,hv]
  exact e

def transformed (x : X) (w a : E) :=
  let J := frameD C C' (C.c x)
  fderiv ℝ (fderiv ℝ (C.transition C')) (C.c x) (0,w) (0,a) +
    symbol C' g (C'.c x) (J w) (J a)

theorem transformed_I (h : x ∈ C.c.source) (h' : x ∈ C'.c.source) (w a : E) :
    transformed C C' g x (I • w) a = I • transformed C C' g x w a := by
  have hd := hessian_I ((C.transition_smooth C' h h').of_le (by simp))
    (C.transition_near C' h h') (0,a) w
  unfold transformed
  dsimp only
  rw [hd,map_smul,symbol_I C' g (C'.c.map_source h'),_root_.smul_apply,smul_add]

theorem metric_compare (h : x ∈ C.c.source) (h' : x ∈ C'.c.source) (w a b : E) :
    let J := frameD C C' (C.c x)
    let Q := form C' g (C'.c x)
    Q (transformed C C' g x w a) (J b) + Q (J a) (transformed C C' g x w b) =
      Q (J (symbol C g (C.c x) w a)) (J b) + Q (J a) (J (symbol C g (C.c x) w b)) := by
  let y := C.c x
  let z := C'.c x
  let T := exchange C C'
  let d := derivativeFrame C C'
  let K := C.transition C'
  let J := frameD C C' y
  have he := exchange_chart C C' h h'
  have ht := exchange_derivative C C' h h'
  have hs (a : E) := derivativeFrame_smooth C C' h h' a
  have hG (u v : E) : ContDiffAt ℝ ∞ (fun z => form C' g z u v) (T y) := by
    have hz : T y ∈ C'.c.target := by
      unfold T y
      rw [he]
      exact C'.c.map_source h'
    exact MetricChart.pairing_smooth C' g hz u v
  have hm := moving_pair (g := form C' g) (u := T) (a := d a) (b := d b) hG
    ht.differentiableAt.mdifferentiableAt (hs a).1.mdifferentiableAt
    (hs b).1.mdifferentiableAt ((0:B),w)
  have h₁ : mder T y ((0:B),w) = (0,J w) := by
    unfold mder
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (exchange C C') (C.c x) _ = _
    rw [ht.fderiv]
    exact Prod.ext (map_zero (fderiv ℂ (C.baseTransition C') (C.c x).1))
      (vertical_eq (C.transition_near C' h h').self_of_nhds w)
  have h₂ (a : E) : mder (d a) y ((0:B),w) =
      fderiv ℝ (fderiv ℝ K) y ((0:B),w) (0,a) := by
    unfold mder
    rw [mfderiv_eq_fderiv]
    exact (hs a).2 _
  have hg : fderiv ℝ (fun t => form C g t a b) y ((0:B),w) =
      mder (fun t => form C' g (T t) (d a t) (d b t)) y ((0:B),w) := by
    unfold mder
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun ((form_germ C C' g h h' a b).fderiv_eq (𝕜 := ℝ)) (0,w)
  have eu (a : E) : d a y = J a := vertical_eq (C.transition_near C' h h').self_of_nhds a
  have hz : T y = z := he
  rw [hm,h₁,h₂,h₂,eu,eu,hz] at hg
  unfold y z at hg
  rw [symbol_metric C g (C.c.map_source h),symbol_metric C' g (C'.c.map_source h'),
    form_overlap C C' g h h',form_overlap C C' g h h'] at hg
  dsimp only [transformed]
  rw [map_add,LinearMap.add_apply,map_add,← add_assoc]
  unfold J frameD K y at hg
  unfold frameD
  exact (by linear_combination -hg)


theorem symbol_change (h : x ∈ C.c.source) (h' : x ∈ C'.c.source) :
    FiberChange (C.transition C') (symbol C g) (symbol C' g) (C.c x) (C'.c x) := by
  let J := frameD C C' (C.c x)
  let H := MetricChart.hermitian C' g (C'.c.map_source h')
  let R := transformed C C' g x
  let S := fun w a => J (symbol C g (C.c x) w a)
  have hS (w a : E) : S (I • w) a = I • S w a := by
    unfold S
    rw [symbol_I C g (C.c.map_source h),_root_.smul_apply,map_smul]
  have hR (w a : E) : R (I • w) a = I • R w a := transformed_I C C' g h h' w a
  have hl (a b : E) : H.form a (I • b) = I * H.form a b := H.linear_I _ _
  have hr (a b : E) : H.form (I • a) b = -I * H.form a b := by
    rw [H.symm (I • a) b,hl,star_mul,show star I = -I from Complex.conj_I,← H.symm a b,mul_comm]
  have hp (w a b : E) : H.form (R w a) (J b) + H.form (J a) (R w b) =
      H.form (S w a) (J b) + H.form (J a) (S w b) := metric_compare C C' g h h' w a b
  have he (w a b : E) : H.form (R w a) (J b) = H.form (S w a) (J b) := by
    have hv := hp (I • w) a b
    simp only [hR,hS,hl,hr] at hv
    apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp)
    linear_combination I * hp w a b - hv
  intro w a
  rw [((C.transition_smooth C' h h').of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
    |>.isSymmSndFDerivAt (by simp)).eq (0,a)]
  change R w a = S w a
  apply sub_eq_zero.mp
  by_contra hn
  let d := R w a - S w a
  obtain ⟨b,hb⟩ : ∃ b, J b = d := by
    let u := (C'.frame h').symm d
    exact ⟨C.frame h u,(C.frame_change C' h h' u).symm.trans (LinearEquiv.apply_symm_apply _ _)⟩
  have hz : H.form d d = 0 := by
    have hj := he w a b
    rw [hb] at hj
    change H.form (R w a - S w a) d = 0
    rw [map_sub H.form,LinearMap.sub_apply,hj,sub_self]
  have ht := H.pos d hn
  rw [hz] at ht
  exact lt_irrefl _ ht

end FiberChern
end NonlinearBKNMorphism.Vertical.Native
