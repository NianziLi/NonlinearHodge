import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import NonlinearBKNMorphism.Geometry.Mabuchi.WeakPoissonForDivergence
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeLieDerivative
import NonlinearBKNMorphism.Geometry.KahlerFibrations.NormalizedPrimitiveNaturality
import Mathlib.Algebra.Module.Projective

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Manifold Topology InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- Li–Sheng, §5, Proposition 5.28.  Chart-wise variation of a Kähler form,
   with real dᶜu = −du ∘ J / 2. -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma affineD (x v : E) :
    HasDerivAt (fun s : ℝ => x + s • v) v (0 : ℝ) := by
  have h := (hasDerivAt_const (0 : ℝ) x).add
    ((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) v))
  simp at h
  exact h

private lemma linearPost {A : E → F} {x : E}
    (L : F →L[ℝ] F) (ha : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => L (A y)) x := by
  have h := L.hasFDerivAt.differentiableAt.comp x ha
  exact h

private lemma alongD {A : E → F} {x : E}
    (ha : DifferentiableAt ℝ A x) (v : E) :
    HasDerivAt (fun s : ℝ => A (x + s • v)) (fderiv ℝ A x v) 0 := by
  have ha0 : HasFDerivAt A (fderiv ℝ A x)
      ((fun s : ℝ => x + s • v) 0) := by
    simpa only [zero_smul, add_zero] using ha.hasFDerivAt
  have hd := (ha0.comp (0 : ℝ) (affineD x v).hasFDerivAt).hasDerivAt
  change HasDerivAt (fun s : ℝ => A (x + s • v))
    (fderiv ℝ A x ((1 : ℝ) • v)) 0 at hd
  simpa only [one_smul] using hd

private lemma alongEventually {x : E} {P : E → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) (v : E) :
    ∀ᶠ s in 𝓝 (0 : ℝ), P (x + s • v) := by
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (affineD x v).continuousAt.tendsto
  exact ht.eventually h

private lemma evalD {L : ℝ → E →L[ℝ] F} {P : E →L[ℝ] F}
    {v : ℝ → E} {w : E} {t : ℝ}
    (h : HasDerivAt L P t) (k : HasDerivAt v w t) :
    HasDerivAt (fun s => L s (v s)) (P (v t) + L t w) t := by
  simpa [add_comm] using! (h.hasFDerivAt.clm_apply k.hasFDerivAt).hasDerivAt

private lemma fixedD {L : ℝ → E →L[ℝ] F} {P : E →L[ℝ] F} {t : ℝ}
    (h : HasDerivAt L P t) (w : E) :
    HasDerivAt (fun s => L s w) (P w) t := by
  simpa only [map_zero, add_zero] using! evalD h (hasDerivAt_const t w)

private lemma lineApplyD {A : E → E →L[ℝ] F} {x : E}
    (ha : DifferentiableAt ℝ A x) (v : E)
    {p : ℝ → E} {d : E} (hp : HasDerivAt p d (0 : ℝ)) :
    HasDerivAt (fun s : ℝ => A (x + s • v) (p s))
      (fderiv ℝ A x v (p 0) + A x d) 0 := by
  simpa only [zero_smul, add_zero] using! evalD (alongD ha v) hp

private lemma lineFixedD {A : E → E →L[ℝ] F} {x : E}
    (ha : DifferentiableAt ℝ A x) (v p : E) :
    HasDerivAt (fun s : ℝ => A (x + s • v) p)
      (fderiv ℝ A x v p) 0 := by
  exact fixedD (alongD ha v) p

private lemma linePairD {A : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (ha : DifferentiableAt ℝ A x) (v : E)
    {p q : ℝ → E} {d e : E}
    (hp : HasDerivAt p d (0 : ℝ)) (hq : HasDerivAt q e (0 : ℝ)) :
    HasDerivAt (fun s : ℝ => A (x + s • v) (p s) (q s))
      (fderiv ℝ A x v (p 0) (q 0) + A x d (q 0) + A x (p 0) e) 0 := by
  have hl := lineApplyD (F := E →L[ℝ] ℝ) ha v hp
  have hr := evalD hl hq
  simpa only [zero_smul, add_zero, add_apply] using! hr

private lemma sameD {f g : ℝ → ℝ} {d e : ℝ}
    (hf : HasDerivAt f d 0) (hg : HasDerivAt g e 0)
    (he : g =ᶠ[𝓝 (0 : ℝ)] f) : d = e := by
  have hh : HasDerivAt g d 0 := hf.congr_of_eventuallyEq he
  exact hh.unique hg

private lemma skewPair {B : E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ v, B v v = 0) (a b : E) : B a b + B b a = 0 := by
  simpa only [map_add, add_apply, h a, h b,
    zero_add, add_zero, add_comm] using h (a + b)

private lemma diffAlternating {A : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (ha : DifferentiableAt ℝ A x)
    (h : ∀ᶠ y in 𝓝 x, ∀ p, A y p p = 0) (v p : E) :
    fderiv ℝ A x v p p = 0 := by
  have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => A (x + s • v) p p) := by
    filter_upwards [alongEventually h v] with s hs
    exact (hs p).symm
  have hl := lineFixedD (F := E →L[ℝ] ℝ) ha v p
  exact sameD (fixedD hl p) (hasDerivAt_const (0 : ℝ) (0 : ℝ)) he

private lemma contractionD {A : E → E →L[ℝ] E →L[ℝ] ℝ}
    {W : E → E} {p : E → E →L[ℝ] ℝ} {x : E}
    (ha : DifferentiableAt ℝ A x) (hw : DifferentiableAt ℝ W x)
    (hp : DifferentiableAt ℝ p x)
    (he : ∀ᶠ y in 𝓝 x, A y (W y) = p y) (a b : E) :
    fderiv ℝ A x a (W x) b + A x (fderiv ℝ W x a) b =
      fderiv ℝ p x a b := by
  have he' : (fun s : ℝ => p (x + s • a) b) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => A (x + s • a) (W (x + s • a)) b) := by
    filter_upwards [alongEventually he a] with s hs
    exact (DFunLike.congr_fun hs b).symm
  have hm := lineApplyD (F := E →L[ℝ] ℝ) ha a (alongD hw a)
  have hl := fixedD hm b
  have hr := lineFixedD hp a b
  have hh := sameD hl hr he'
  simpa only [zero_smul, add_zero, add_apply] using! hh

private lemma pullAlong_apply {W : E → E} {x : E}
    (hw : DifferentiableAt ℝ W x) (A : E → E →L[ℝ] E →L[ℝ] ℝ)
    (s : ℝ) (a b : E) :
    pullAlong A W x s a b =
      A (x + s • W x) (a + s • fderiv ℝ W x a) (b + s • fderiv ℝ W x b) := by
  have hh : HasFDerivAt (fun y : E => y + s • W y)
      (ContinuousLinearMap.id ℝ E + s • fderiv ℝ W x) x :=
    (ContinuousLinearMap.id ℝ E).hasFDerivAt.add (hw.hasFDerivAt.const_smul s)
  exact congrArg (fun P : E →L[ℝ] E => A (x + s • W x) (P a) (P b)) hh.fderiv

/-- Cartan's formula for a closed two-form. Differentiating the
    contraction and using the cyclic equation for dA computes the
    infinitesimal pullback on both covariant arguments. -/
private lemma cartanClosed {A : E → E →L[ℝ] E →L[ℝ] ℝ}
    {W : E → E} {p : E → E →L[ℝ] ℝ} {x : E}
    (ha : DifferentiableAt ℝ A x) (hw : DifferentiableAt ℝ W x)
    (hp : DifferentiableAt ℝ p x)
    (halt : ∀ᶠ y in 𝓝 x, ∀ v, A y v v = 0)
    (he : ∀ᶠ y in 𝓝 x, A y (W y) = p y)
    (hclosed : ∀ a b c : E, fderiv ℝ A x a b c +
      fderiv ℝ A x b c a + fderiv ℝ A x c a b = 0) (a b : E) :
    HasDerivAt (fun s => pullAlong A W x s a b) (exteriorOne p x a b) 0 := by
  have hx : ∀ v, A x v v = 0 := halt.self_of_nhds
  have h : fderiv ℝ A x (W x) a b + A x (fderiv ℝ W x a) b +
      A x a (fderiv ℝ W x b) = exteriorOne p x a b := by
    unfold exteriorOne
    rw [← contractionD ha hw hp he a b, ← contractionD ha hw hp he b a]
    linarith only [hclosed (W x) a b,
      skewPair (diffAlternating ha halt a) b (W x),
      skewPair hx (fderiv ℝ W x b) a]
  rw [← h]
  have hd := linePairD ha (W x) (affineD a (fderiv ℝ W x a))
    (affineD b (fderiv ℝ W x b))
  simpa only [pullAlong_apply hw, zero_smul, add_zero] using! hd


end Calculus

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

/-- Infinitesimal real holomorphic symmetries of the complex structure.
    In holomorphic coordinates ℒ_V J = 0 says that DV commutes with J.
    Zero extension merely fixes the representation off the patch. -/
def holomorphicFields (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] :
    Submodule ℝ (Patch n Y → Coord n → Coord n) where
  carrier := {V | V ∈ poissonFields n Y ∧ ∀ c z, z ∈ c.dom →
    ContDiffAt ℝ ∞ (V c) z ∧ ∀ a : Coord n,
    fderiv ℝ (V c) z (Complex.I • a) = Complex.I • fderiv ℝ (V c) z a}
  zero_mem' := by
    refine ⟨(poissonFields n Y).zero_mem,?_⟩
    intro c z hz
    refine ⟨contDiffAt_const,?_⟩
    intro a
    change fderiv ℝ (fun _ : Coord n => (0 : Coord n)) z (Complex.I • a) =
      Complex.I • fderiv ℝ (fun _ : Coord n => (0 : Coord n)) z a
    simp
  add_mem' := by
    intro V W hV hW
    refine ⟨(poissonFields n Y).add_mem hV.1 hW.1,?_⟩
    intro c z hz
    obtain ⟨hv,hv'⟩ := hV.2 c z hz
    obtain ⟨hw,hw'⟩ := hW.2 c z hz
    refine ⟨hv.add hw,?_⟩
    intro a
    have hd : fderiv ℝ ((V + W) c) z = fderiv ℝ (V c) z + fderiv ℝ (W c) z :=
      ((hv.differentiableAt (by simp)).hasFDerivAt.add
        (hw.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hd,add_apply,add_apply,hv',hw',smul_add]
  smul_mem' := by
    intro r V hV
    refine ⟨(poissonFields n Y).smul_mem r hV.1,?_⟩
    intro c z hz
    obtain ⟨hv,hv'⟩ := hV.2 c z hz
    have hconst : ContDiffAt ℝ ∞ (fun _ : Coord n => r) z := contDiffAt_const
    refine ⟨hconst.smul hv,?_⟩
    intro a
    have hd : fderiv ℝ ((r • V) c) z = r • fderiv ℝ (V c) z :=
      ((hv.differentiableAt (by simp)).hasFDerivAt.const_smul r).fderiv
    rw [hd,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hv',smul_comm]

abbrev TwoCoefficients (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] :=
  ∀ c : Patch n Y, c.dom → Coord n → Coord n → ℝ

def insertion (A : Forms n Y) (V : holomorphicFields n Y) (c : Patch n Y)
    (z : Coord n) : Coord n →L[ℝ] ℝ := A c z (V.val c z)

variable {A : Forms n Y}

lemma smoothInsertion (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (insertion A V c) z :=
  ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).clm_apply (V.property.2 c z hz).1

/-- Cartan's formula expressed with the actual infinitesimal pullback. -/
lemma lie_formula (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    lieTwo (A c) (V.val c) z a b = exteriorOne (insertion A V c) z a b := by
  have ha := ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have hv := (V.property.2 c z hz).1.differentiableAt (by simp)
  have hp := (smoothInsertion hA V c z hz).differentiableAt (by simp)
  refine (cartanClosed ha hv hp ?_ (Eventually.of_forall (fun _ => rfl))
    ((hA.1 c).2.2 z hz).2.2.2 a b).deriv
  filter_upwards [c.openDom.mem_nhds hz] with w hw
  exact ((hA.1 c).2.2 w hw).1

def lieMap (hA : Kahler A) : holomorphicFields n Y →ₗ[ℝ] TwoCoefficients n Y where
  toFun V c z a b := exteriorOne (insertion A V c) z.val a b
  map_add' V W := by
    funext c z a b
    have h (X : holomorphicFields n Y) :=
      ((smoothInsertion hA X c z z.property).differentiableAt (by simp)).hasFDerivAt
    have he : insertion A (V+W) c = insertion A V c + insertion A W c := by
      funext w
      exact map_add (A c w) _ _
    change exteriorOne (insertion A (V+W) c) z.val a b =
      exteriorOne (insertion A V c) z.val a b + exteriorOne (insertion A W c) z.val a b
    unfold exteriorOne
    rw [he,((h V).add (h W)).fderiv]
    simp only [add_apply]
    ring
  map_smul' r V := by
    funext c z a b
    have h := ((smoothInsertion hA V c z z.property).differentiableAt (by simp)).hasFDerivAt
    have he : insertion A (r • V) c = r • insertion A V c := by
      funext w
      exact map_smul (A c w) _ _
    change exteriorOne (insertion A (r • V) c) z.val a b =
      r * exteriorOne (insertion A V c) z.val a b
    unfold exteriorOne
    rw [he,(h.const_smul r).fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

private lemma scalarSmooth (u : smoothFunctions n Y) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (u.val ∘ c.param) z :=
  (u.property.2 c).contDiffAt (c.openDom.mem_nhds hz)

private lemma firstD (u : smoothFunctions n Y) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) :
    DifferentiableAt ℝ (u.val ∘ c.param) z :=
  (scalarSmooth u c z hz).differentiableAt (by simp)

private lemma secondD (u : smoothFunctions n Y) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) :
    DifferentiableAt ℝ (fderiv ℝ (u.val ∘ c.param)) z :=
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ (u.val ∘ c.param)) z :=
    (scalarSmooth u c z hz).fderiv_right (by simp)
  hs.differentiableAt (by simp)

def ddCMap : smoothFunctions n Y →ₗ[ℝ] TwoCoefficients n Y where
  toFun u c z a b := ddc u.val c z a b
  map_add' u v := by
    funext c z a b
    have he : fderiv ℝ ((u+v).val ∘ c.param) =ᶠ[𝓝 z.val]
        fderiv ℝ (u.val ∘ c.param) + fderiv ℝ (v.val ∘ c.param) := by
      filter_upwards [c.openDom.mem_nhds z.property] with w hw
      exact ((firstD u c w hw).hasFDerivAt.add (firstD v c w hw).hasFDerivAt).fderiv
    have hd := (((secondD u c z z.property).hasFDerivAt.add
      (secondD v c z z.property).hasFDerivAt).congr_of_eventuallyEq he).fderiv
    change ddc (u+v).val c z a b = ddc u.val c z a b + ddc v.val c z a b
    unfold ddc
    rw [hd]
    simp only [add_apply]
    ring
  map_smul' r u := by
    funext c z a b
    have he : fderiv ℝ ((r • u).val ∘ c.param) =ᶠ[𝓝 z.val]
        r • fderiv ℝ (u.val ∘ c.param) := by
      filter_upwards [c.openDom.mem_nhds z.property] with w hw
      exact ((firstD u c w hw).hasFDerivAt.const_smul r).fderiv
    have hd := (((secondD u c z z.property).hasFDerivAt.const_smul r).congr_of_eventuallyEq he).fderiv
    change ddc (r • u).val c z a b = r * ddc u.val c z a b
    unfold ddc
    rw [hd]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

lemma ddC_congr {u v : smoothFunctions n Y} (he : realDifferential u = realDifferential v) :
    ddCMap u = ddCMap v := by
  funext c z a b
  have h : fderiv ℝ (u.val ∘ c.param) =ᶠ[𝓝 z.val] fderiv ℝ (v.val ∘ c.param) := by
    filter_upwards [c.openDom.mem_nhds z.property] with w hw
    exact congrFun (congrFun he c) ⟨w,hw⟩
  change ddc u.val c z a b = ddc v.val c z a b
  unfold ddc
  rw [h.fderiv_eq]

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- A linear choice followed by the normalized inverse of the first
    differential gives a linear componentwise normalized potential.
    No connectedness or common choice of additive constants is needed. -/
theorem normalized_of_range (hA : Kahler A)
    (hex : ∀ V, lieMap hA V ∈ LinearMap.range (ddCMap (n := n) (Y := Y))) :
    ∃ P : holomorphicFields n Y →ₗ[ℝ] smoothFunctions n Y, ∀ V,
      (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ddc (P V).val c z a b =
        lieTwo (A c) (V.val c) z a b) ∧
      ∀ x, (∫ y in connectedComponent x, (P V).val y ∂kahlerVolume A) = 0 := by
  obtain ⟨N,hN,_⟩ := (normalizedPrimitiveNaturality A hA).1
  let D := ddCMap (n := n) (Y := Y)
  obtain ⟨S,hS⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let Q := (S.comp ((lieMap hA).codRestrict (LinearMap.range D) hex))
  let P := N.comp (realDifferential.rangeRestrict.comp Q)
  refine ⟨P,?_⟩
  intro V
  refine ⟨?_,(hN (realDifferential.rangeRestrict (Q V))).2⟩
  have he : realDifferential (P V) = realDifferential (Q V) :=
    (hN (realDifferential.rangeRestrict (Q V))).1
  have hq : ddCMap (Q V) = lieMap hA V := by
    exact congrArg Subtype.val (LinearMap.congr_fun hS
      ((lieMap hA).codRestrict (LinearMap.range D) hex V))
  have hp := (ddC_congr he).trans hq
  intro c z hz a b
  rw [lie_formula hA V c z hz a b]
  exact congrFun (congrFun (congrFun (congrFun hp c) ⟨z,hz⟩) a) b

lemma variation_dim_zero (hn : n = 0) (hA : Kahler A)
    (V : holomorphicFields n Y) :
    lieMap hA V ∈ LinearMap.range (ddCMap (n := n) (Y := Y)) := by
  subst n
  refine ⟨0,?_⟩
  rw [map_zero]
  funext c z a b
  change 0 = exteriorOne (insertion A V c) z a b
  rw [Subsingleton.elim a b]
  exact (sub_self _).symm

abbrev Scalar (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] := ↥(smoothPoissonScalars n Y)

def underlying (V : holomorphicFields n Y) : poissonFields n Y :=
  ⟨V.val,V.property.1⟩

def residual (hA : Kahler A) (V : holomorphicFields n Y) (u : Scalar n Y) :
    poissonFields n Y := (2 : ℝ) • underlying V - poissonGrad hA u

lemma residual_pair (hA : Kahler A) (V : holomorphicFields n Y) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a : Coord n) :
    A c z ((residual hA V u).val c z) a =
      2 * insertion A V c z a + fderiv ℝ (u.val ∘ c.param) z (Complex.I • a) := by
  have hg := (kahlerGradientIn_spec ((hA.1 c).2.2 z hz).2.2.1
    (fderiv ℝ (u.val ∘ c.param) z)).2 (Complex.I • a)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at hg
  change A c z ((2 : ℝ) • V.val c z - (poissonGrad hA u).val c z) a =
    2 * A c z (V.val c z) a + _
  rw [poissonGrad_in_patch hA u c z hz,map_sub,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,← hg,sub_eq_add_neg]
  rfl

/-- The weak Poisson construction at gradient level.  Projection does
    not refer to scalar means, so it also works on disconnected Y. -/
lemma residual_approximation (hA : Kahler A) (V : holomorphicFields n Y) :
    ∃ u : ℕ → Scalar n Y,
      CauchySeq (fun i => poissonTestGrad hA (u i)) ∧
      (∀ φ : Scalar n Y, Tendsto
        (fun i => poissonFieldPair A (residual hA V (u i)) (poissonGrad hA φ))
          atTop (𝓝 0)) := by
  let S := LinearMap.range (poissonTestGrad hA)
  let K := S.topologicalClosure
  have hclosed : IsClosed (K : Set (PoissonL2 hA)) := isClosed_closure
  letI : CompleteSpace K := hclosed.completeSpace_coe
  let w := poissonL2In hA ((2 : ℝ) • underlying V)
  let v := K.starProjection w
  have hv : v ∈ closure (S : Set (PoissonL2 hA)) := (K.orthogonalProjectionOnto w).property
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have hu (i : ℕ) : ∃ u : Scalar n Y, poissonTestGrad hA u = s i := hs i
  choose u hu using hu
  have hseq : (fun i => poissonTestGrad hA (u i)) = s := funext hu
  refine ⟨u, ?_, ?_⟩
  · rw [hseq]
    exact ht.cauchySeq
  intro φ
  have hp : poissonTestGrad hA φ ∈ K := subset_closure (show poissonTestGrad hA φ ∈ S from ⟨φ,rfl⟩)
  have horth : ⟪w-v,poissonTestGrad hA φ⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact K.sub_starProjection_mem_orthogonal w _ hp
  have ht' : Tendsto (fun i => ⟪w - s i,poissonTestGrad hA φ⟫_ℝ) atTop
      (𝓝 ⟪w-v,poissonTestGrad hA φ⟫_ℝ) :=
    (tendsto_const_nhds.sub ht).inner tendsto_const_nhds
  rw [horth] at ht'
  apply ht'.congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [← poissonL2In_inner hA,residual,map_sub,← hu i]
  rfl

lemma lie_coefficients (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    lieMap hA V c ⟨z,hz⟩ a b =
      fderiv ℝ (A c) z (V.val c z) a b + A c z (fderiv ℝ (V.val c) z a) b +
        A c z a (fderiv ℝ (V.val c) z b) := by
  have ha := ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have hv := (V.property.2 c z hz).1.differentiableAt (by simp)
  have hp := (smoothInsertion hA V c z hz).differentiableAt (by simp)
  have halt : ∀ᶠ y in 𝓝 z, ∀ p, A c y p p = 0 := by
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact ((hA.1 c).2.2 w hw).1
  have he : ∀ᶠ w in 𝓝 z, A c w (V.val c w) = insertion A V c w :=
    Eventually.of_forall (fun _ => rfl)
  change exteriorOne (insertion A V c) z a b = _
  unfold exteriorOne
  rw [← contractionD ha hv hp he a b, ← contractionD ha hv hp he b a]
  linarith only [((hA.1 c).2.2 z hz).2.2.2 (V.val c z) a b,
    skewPair (diffAlternating ha halt a) b (V.val c z),
    skewPair (halt.self_of_nhds) (fderiv ℝ (V.val c) z b) a]

/-- The infinitesimal symmetry condition makes the Lie derivative (1,1). -/
lemma lie_type (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    lieMap hA V c ⟨z,hz⟩ (Complex.I • a) (Complex.I • b) =
      lieMap hA V c ⟨z,hz⟩ a b := by
  have ha := ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have ht : ∀ᶠ w in 𝓝 z, ∀ a b : Coord n,
      A c w (Complex.I • a) (Complex.I • b) = A c w a b := by
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact ((hA.1 c).2.2 w hw).2.1
  let v := V.val c z
  have he : fderiv ℝ (A c) z v (Complex.I • a) (Complex.I • b) =
      fderiv ℝ (A c) z v a b := by
    refine sameD (fixedD (lineFixedD ha v (Complex.I • a)) (Complex.I • b))
      (fixedD (lineFixedD ha v a) b) ?_
    filter_upwards [alongEventually ht v] with s hs
    exact (hs a b).symm
  have hJ := (V.property.2 c z hz).2
  rw [lie_coefficients,lie_coefficients,hJ,hJ,ht.self_of_nhds,ht.self_of_nhds,he]

/-- A residual covector field. The factor two makes its weak divergence
    the same as that of the projection residual. -/
def defect (A : Forms n Y) (V : holomorphicFields n Y) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) : Coord n →L[ℝ] ℝ :=
  (2 : ℝ) • insertion A V c z + rotateCovector n (fderiv ℝ (u.val ∘ c.param) z)

lemma defect_pair (hA : Kahler A) (V : holomorphicFields n Y) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    defect A V u c z = A c z ((residual hA V u).val c z) :=
  ContinuousLinearMap.ext (fun a => (residual_pair hA V u c z hz a).symm)

lemma defect_exterior (hA : Kahler A) (V : holomorphicFields n Y) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    exteriorOne (defect A V u c) z a b =
      2 * (lieMap hA V c ⟨z,hz⟩ a b - ddc u.val c z a b) := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ (u.val ∘ c.param)) z :=
    (u.property.2 c z hz).fderiv_right (by simp)
  have ha := ((smoothInsertion hA V c z hz).differentiableAt (by simp)).hasFDerivAt
  have hb := (rotateCovector n).hasFDerivAt.comp z
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hd := ((ha.const_smul (2 : ℝ)).add hb).fderiv
  have he (p q : Coord n) : fderiv ℝ (defect A V u c) z p q =
      2 * fderiv ℝ (insertion A V c) z p q +
      fderiv ℝ (fderiv ℝ (u.val ∘ c.param)) z p (Complex.I • q) :=
    DFunLike.congr_fun (DFunLike.congr_fun hd p) q
  change exteriorOne (defect A V u c) z a b =
    2 * (exteriorOne (insertion A V c) z a b - ddc u.val c z a b)
  unfold exteriorOne ddc
  rw [he,he]
  ring

lemma defect_type (hA : Kahler A) (V : holomorphicFields n Y) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    exteriorOne (defect A V u c) z (Complex.I • a) (Complex.I • b) =
      exteriorOne (defect A V u c) z a b := by
  rw [defect_exterior hA V u c z hz, defect_exterior hA V u c z hz,
    lie_type hA V c z hz]
  have hu : ContDiffAt ℝ ∞ (u.val ∘ c.param) z := u.property.2 c z hz
  have hs := hu.isSymmSndFDerivAt (by simp)
  unfold ddc
  simp only [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
    hs (Complex.I • b) a, hs (Complex.I • a) b]
  ring

/-- Smooth exact real (1,1) errors for which the trace vanishes in the
    weak limit.  The approximants to the primitive are Cauchy in L². -/
theorem weakPotentialApproximation (hA : Kahler A) (V : holomorphicFields n Y) :
    ∃ u : ℕ → Scalar n Y, CauchySeq (fun i => poissonTestGrad hA (u i)) ∧
      CauchySeq (fun i => poissonL2In hA (residual hA V (u i))) ∧
      (∀ φ : Scalar n Y, Tendsto
        (fun i => poissonFieldPair A (residual hA V (u i)) (poissonGrad hA φ))
          atTop (𝓝 0)) ∧
      ∀ i (c : Patch n Y) z, z ∈ c.dom →
        defect A V (u i) c z = A c z ((residual hA V (u i)).val c z) ∧
        ∀ a b : Coord n,
          exteriorOne (defect A V (u i) c) z a b =
            2 * (lieTwo (A c) (V.val c) z a b - ddc (u i).val c z a b) ∧
          exteriorOne (defect A V (u i) c) z (Complex.I • a) (Complex.I • b) =
            exteriorOne (defect A V (u i) c) z a b := by
  obtain ⟨u,hc,ht⟩ := residual_approximation hA V
  refine ⟨u,hc,?_,ht,?_⟩
  · obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
    have hr : Tendsto (fun i => poissonL2In hA (residual hA V (u i))) atTop
        (𝓝 (poissonL2In hA ((2 : ℝ) • underlying V) - w)) := by
      simp only [residual,map_sub]
      exact tendsto_const_nhds.sub hw
    exact hr.cauchySeq
  · intro i c z hz
    refine ⟨defect_pair hA V (u i) c z hz,?_⟩
    intro a b
    rw [lie_formula hA V c z hz a b]
    exact ⟨defect_exterior hA V (u i) c z hz a b, defect_type hA V (u i) c z hz a b⟩

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
