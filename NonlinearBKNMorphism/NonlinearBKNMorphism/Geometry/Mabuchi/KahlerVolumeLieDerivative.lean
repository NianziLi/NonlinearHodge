import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Manifold Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

/- Source: Harmonic maps to (ℋ₀,g_{L²}), near Proposition 5.27,
   line 2212. This is the auxiliary volume variation in the calculation
   of the Mabuchi derivative of a normalized potential.

   The convention here is dᶜf = -df ∘ J. The imported ddc uses half
   this normalization. The lemma fullDDC checks the conversion.

   The proof first establishes the identity on arbitrary open coordinate
   domains, independently of a choice of cohomology representative or
   extensions outside those domains. It then specializes to the project's
   Kähler forms, real cohomology class and normalized potentials. -/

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

/-- Exterior derivative of a one-form on fixed coordinate vectors. -/
def exteriorOne (p : E → E →L[ℝ] ℝ) (x a b : E) : ℝ :=
  fderiv ℝ p x a b - fderiv ℝ p x b a

/-- Pullback by Φₛ(y) = y + s W(y). Its initial velocity is W.
    Both covariant arguments are transported by the differential of Φₛ. -/
def pullAlong (A : E → E →L[ℝ] E →L[ℝ] ℝ) (W : E → E)
    (x : E) (s : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  let phi : E → E := fun y => y + s • W y
  let P := fderiv ℝ phi x
  (((A (phi x)).comp P).flip.comp P).flip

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

/-- A positive bilinear pairing identifies a finite-dimensional real
    space with its dual. Sampling on a basis gives an injection back
    from the dual, so an injective pairing is also surjective. -/
private lemma positiveIsInvertible [FiniteDimensional ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ)
    (hp : ∀ v : E, v ≠ 0 → 0 < G v v) : G.IsInvertible := by
  classical
  have hi : Function.Injective G.toLinearMap := by
    intro x y he
    change G x = G y at he
    by_contra hn
    have hz : G (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hh := hp (x - y) (sub_ne_zero.mpr hn)
    rw [hz] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  let b := Module.finBasis ℝ E
  let sample : (E →L[ℝ] ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    { toFun := fun p i => p (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : (E →L[ℝ] ℝ) →ₗ[ℝ] E := b.equivFun.symm.toLinearMap.comp sample
  have hL : Function.Injective L := by
    intro p q h
    have hv : sample p = sample q := b.equivFun.symm.injective h
    have he : p.toLinearMap = q.toLinearMap := by
      apply b.ext
      intro i
      exact congrFun hv i
    exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun he v)
  have hsL : Function.Surjective (L.comp G.toLinearMap) := by
    rw [← LinearMap.injective_iff_surjective]
    exact hL.comp hi
  have hs : Function.Surjective G.toLinearMap := by
    intro p
    obtain ⟨v, hv⟩ := hsL (L p)
    exact ⟨v, hL hv⟩
  let e := LinearEquiv.ofBijective G.toLinearMap ⟨hi, hs⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

private lemma inversePair (G : E →L[ℝ] E →L[ℝ] ℝ) (h : G.IsInvertible)
    (p : E →L[ℝ] ℝ) : G (ContinuousLinearMap.inverse G p) = p := by
  rcases h with ⟨e, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply p

private lemma inverseApplyDiff [CompleteSpace E]
    {G : E → E →L[ℝ] F} {p : E → F} {x : E}
    (hg : DifferentiableAt ℝ G x) (hp : DifferentiableAt ℝ p x)
    (hi : (G x).IsInvertible) :
    DifferentiableAt ℝ (fun y => ContinuousLinearMap.inverse (G y) (p y)) x := by
  have hs : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (G x) :=
    hi.contDiffAt_map_inverse
  have hd : DifferentiableAt ℝ (fun y => ContinuousLinearMap.inverse (G y)) x :=
    (hs.differentiableAt (by simp)).comp x hg
  exact (hd.hasFDerivAt.clm_apply hp.hasFDerivAt).differentiableAt

end Calculus

section Wedge

/- Equal values and derivatives pass through the finite sums and
   products in the alternating expression for ωⁿ/n!. The two base
   points are the curve time and the initial deformation parameter. -/
private def CommonJet (t r : ℝ) (f g : ℝ → ℝ) : Prop :=
  f t = g r ∧ ∃ d : ℝ, HasDerivAt f d t ∧ HasDerivAt g d r

private lemma jetConst (t r c : ℝ) :
    CommonJet t r (fun _ => c) (fun _ => c) :=
  ⟨rfl, 0, hasDerivAt_const t c, hasDerivAt_const r c⟩

variable {t r : ℝ} {f g p q : ℝ → ℝ}

private lemma jetAdd (h : CommonJet t r f g) (k : CommonJet t r p q) :
    CommonJet t r (fun s => f s + p s) (fun s => g s + q s) := by
  rcases h with ⟨he, d, hf, hg⟩
  rcases k with ⟨ke, e, hp, hq⟩
  exact ⟨by simp only [he, ke], d + e, hf.add hp, hg.add hq⟩

private lemma jetMul (h : CommonJet t r f g) (k : CommonJet t r p q) :
    CommonJet t r (fun s => f s * p s) (fun s => g s * q s) := by
  rcases h with ⟨he, d, hf, hg⟩
  rcases k with ⟨ke, e, hp, hq⟩
  refine ⟨by simp only [he, ke], d * p t + f t * e, hf.mul hp, ?_⟩
  rw [he, ke]
  exact hg.mul hq

private lemma jetDiv (h : CommonJet t r f g) (c : ℝ) :
    CommonJet t r (fun s => f s / c) (fun s => g s / c) := by
  simpa only [div_eq_mul_inv] using jetMul h (jetConst t r c⁻¹)

private lemma jetSum {ι : Type*} {u v : ι → ℝ → ℝ} (S : Finset ι)
    (h : ∀ i, CommonJet t r (u i) (v i)) :
    CommonJet t r (fun s => ∑ i ∈ S, u i s) (fun s => ∑ i ∈ S, v i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using jetConst t r 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact jetAdd (h i) ih

private lemma jetProd {ι : Type*} {u v : ι → ℝ → ℝ} (S : Finset ι)
    (h : ∀ i, CommonJet t r (u i) (v i)) :
    CommonJet t r (fun s => ∏ i ∈ S, u i s) (fun s => ∏ i ∈ S, v i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using jetConst t r 1
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact jetMul (h i) ih

/-- Apply the product rule to every term of the imported alternating
    formula, including its factor 1/(2ⁿn!). -/
private lemma jetVolume {m : ℕ} {A B : ℝ → Bilinear m}
    (h : ∀ a b : Coord m, CommonJet t r (fun s => A s a b) (fun s => B s a b)) :
    CommonJet t r (fun s => volumeCoefficient (A s))
      (fun s => volumeCoefficient (B s)) := by
  unfold volumeCoefficient
  apply jetDiv
  apply jetSum
  intro σ
  apply jetMul
  · exact jetConst _ _ _
  · apply jetProd
    intro i
    exact h _ _

private lemma jetDeriv (h : CommonJet t r f g) :
    HasDerivAt f (deriv g r) t := by
  rcases h with ⟨_, d, hf, hg⟩
  rw [hg.deriv]
  exact hf

end Wedge

variable {n : ℕ}

/-- Precomposition of a real covector with J. -/
def rotateCovector (n : ℕ) :
    (Coord n →L[ℝ] ℝ) →L[ℝ] (Coord n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip
    (Complex.I • ContinuousLinearMap.id ℝ (Coord n))

/-- The metric g(v,w) = ω(v,Jw). -/
def metricOf (n : ℕ) : Bilinear n →L[ℝ] Bilinear n :=
  ContinuousLinearMap.compL ℝ (Coord n) (Coord n →L[ℝ] ℝ)
    (Coord n →L[ℝ] ℝ) (rotateCovector n)

lemma metricOf_apply (A : Bilinear n) (v w : Coord n) :
    metricOf n A v w = A v (Complex.I • w) := rfl

private lemma metricSymmetric {B : Bilinear n}
    (halt : ∀ v, B v v = 0)
    (hJ : ∀ v w, B (Complex.I • v) (Complex.I • w) = B v w)
    (v w : Coord n) : metricOf n B v w = metricOf n B w v := by
  have h := hJ v (Complex.I • w)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
  simp only [metricOf_apply]
  linarith only [h, skewPair halt (Complex.I • v) w]

/-- The real one-form dᶜf = -df ∘ J. -/
def dcOne (f : Coord n → ℝ) (z : Coord n) : Coord n →L[ℝ] ℝ :=
  -(rotateCovector n (fderiv ℝ f z))

lemma dcOne_apply (f : Coord n → ℝ) (z v : Coord n) :
    dcOne f z v = -(fderiv ℝ f z (Complex.I • v)) := rfl

/-- Raise the index of df by the inverse metric pairing. -/
def localGrad (A : Coord n → Bilinear n) (f : Coord n → ℝ)
    (z : Coord n) : Coord n :=
  ContinuousLinearMap.inverse (metricOf n (A z)) (fderiv ℝ f z)

private lemma gradPair (A : Coord n → Bilinear n) (f : Coord n → ℝ)
    {z : Coord n} (hp : ∀ v : Coord n, v ≠ 0 → 0 < A z v (Complex.I • v)) :
    metricOf n (A z) (localGrad A f z) = fderiv ℝ f z :=
  inversePair (metricOf n (A z)) (positiveIsInvertible (metricOf n (A z)) hp) _

private lemma iotaGrad (A : Coord n → Bilinear n) (f : Coord n → ℝ)
    {z : Coord n} (hp : ∀ v : Coord n, v ≠ 0 → 0 < A z v (Complex.I • v)) :
    A z (localGrad A f z) = dcOne f z := by
  apply ContinuousLinearMap.ext
  intro v
  have h := DFunLike.congr_fun (gradPair A f hp) (Complex.I • v)
  rw [metricOf_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
  rw [dcOne_apply, ← h, neg_neg]

private lemma dcDiff {f : Coord n → ℝ} {z : Coord n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    DifferentiableAt ℝ (dcOne f) z :=
  (linearPost (rotateCovector n) hf).neg

private lemma gradDiff {A : Coord n → Bilinear n} {f : Coord n → ℝ}
    {z : Coord n} (ha : DifferentiableAt ℝ A z)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (hp : ∀ v : Coord n, v ≠ 0 → 0 < A z v (Complex.I • v)) :
    DifferentiableAt ℝ (localGrad A f) z := by
  have hg : DifferentiableAt ℝ (fun y : Coord n => metricOf n (A y)) z :=
    linearPost (E := Coord n) (F := Bilinear n) (A := A) (x := z)
      (metricOf n) ha
  have hi : (metricOf n (A z)).IsInvertible :=
    positiveIsInvertible (E := Coord n) (metricOf n (A z)) hp
  exact inverseApplyDiff (E := Coord n) (F := Coord n →L[ℝ] ℝ)
    (G := fun y : Coord n => metricOf n (A y)) (p := fderiv ℝ f)
    (x := z) hg hf hi

private lemma dcDerivative {f : Coord n → ℝ} {z : Coord n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (a b : Coord n) :
    fderiv ℝ (dcOne f) z a b =
      -(fderiv ℝ (fderiv ℝ f) z a (Complex.I • b)) := by
  have hl := lineFixedD (dcDiff hf) a b
  have hr := (lineFixedD hf a (Complex.I • b)).neg
  simp only [dcOne_apply] at hl
  exact hl.unique hr

/-- Lie derivative of the two-form with the vector field frozen at t. -/
def lieTwo (A : Coord n → Bilinear n) (W : Coord n → Coord n)
    (z a b : Coord n) : ℝ :=
  deriv (fun s : ℝ => pullAlong A W z s a b) 0

/-- Lie derivative of ωⁿ/n! on the ordered real coordinate axes. -/
def lieVolume (A : Coord n → Bilinear n) (W : Coord n → Coord n)
    (z : Coord n) : ℝ :=
  deriv (fun s : ℝ => volumeCoefficient (pullAlong A W z s)) 0

/-- Pullback of a bilinear form along a real linear map. Taking
    volumeCoefficient after this operation evaluates ωⁿ/n! on the
    images of the ordered real coordinate axes. -/
def frameForm (B : Bilinear n) (P : Coord n →L[ℝ] Coord n) : Bilinear n :=
  (((B.comp P).flip.comp P).flip)

lemma frameForm_apply (B : Bilinear n) (P : Coord n →L[ℝ] Coord n)
    (a b : Coord n) : frameForm B P a b = B (P a) (P b) := rfl

/-- Lie derivative of the volume form evaluated on any fixed tuple
    of real tangent vectors specified by a real linear map. -/
def lieVolumeInFrame (A : Coord n → Bilinear n) (W : Coord n → Coord n)
    (z : Coord n) (P : Coord n →L[ℝ] Coord n) : ℝ :=
  deriv (fun s : ℝ => volumeCoefficient (frameForm (pullAlong A W z s) P)) 0

/-- The local differential identity. All spatial conditions are imposed
    at the point or on its germ. It applies without constraints on the
    values assigned outside the coordinate neighborhood. -/
theorem variationAt (A : ℝ → Coord n → Bilinear n) (f : Coord n → ℝ)
    (t : ℝ) (z : Coord n)
    (ha : DifferentiableAt ℝ (A t) z)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (halt : ∀ᶠ y in 𝓝 z, ∀ v, A t y v v = 0)
    (hJ : ∀ a b, A t z (Complex.I • a) (Complex.I • b) = A t z a b)
    (hpos : ∀ᶠ y in 𝓝 z, ∀ v, v ≠ 0 → 0 < A t y v (Complex.I • v))
    (hclosed : ∀ a b c : Coord n, fderiv ℝ (A t) z a b c +
      fderiv ℝ (A t) z b c a + fderiv ℝ (A t) z c a b = 0)
    (hvel : ∀ a b : Coord n, HasDerivAt (fun s => A s z a b)
      (exteriorOne (dcOne f) z a b) t) :
    let W := localGrad (A t) f
    (∀ a b : Coord n, metricOf n (A t z) a b = metricOf n (A t z) b a) ∧
    metricOf n (A t z) (W z) = fderiv ℝ f z ∧
    A t z (W z) = dcOne f z ∧
    (∀ a b : Coord n, HasDerivAt (fun s => A s z a b)
        (lieTwo (A t) W z a b) t ∧
      lieTwo (A t) W z a b = exteriorOne (dcOne f) z a b) ∧
    HasDerivAt (fun s => volumeCoefficient (A s z))
      (lieVolume (A t) W z) t ∧
    ∀ P : Coord n →L[ℝ] Coord n,
      HasDerivAt (fun s => volumeCoefficient (frameForm (A s z) P))
        (lieVolumeInFrame (A t) W z P) t := by
  let W := localGrad (A t) f
  have hp : ∀ v, v ≠ 0 → 0 < A t z v (Complex.I • v) := hpos.self_of_nhds
  have hw : DifferentiableAt ℝ W z := gradDiff ha hf hp
  have he : ∀ᶠ y in 𝓝 z, A t y (W y) = dcOne f y := by
    filter_upwards [hpos] with y hy
    exact iotaGrad (A t) f (z := y) hy
  have hpull (a b : Coord n) :
      HasDerivAt (fun s => pullAlong (A t) W z s a b)
        (exteriorOne (dcOne f) z a b) 0 :=
    cartanClosed ha hw (dcDiff hf) halt he hclosed a b
  have hj (a b : Coord n) : CommonJet t 0
      (fun s => A s z a b) (fun s => pullAlong (A t) W z s a b) := by
    refine ⟨?_, exteriorOne (dcOne f) z a b, hvel a b, hpull a b⟩
    simp only [pullAlong_apply hw, zero_smul, add_zero]
  refine ⟨metricSymmetric (B := A t z) halt.self_of_nhds hJ,
    gradPair (A t) f hp, iotaGrad (A t) f hp, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨jetDeriv (hj a b), (hpull a b).deriv⟩
  · exact jetDeriv (jetVolume (A := fun s => A s z)
      (B := pullAlong (A t) W z) hj)
  · intro P
    exact jetDeriv (jetVolume (A := fun s => frameForm (A s z) P)
      (B := fun s => frameForm (pullAlong (A t) W z s) P)
      (fun a b => hj (P a) (P b)))

/-- The project's real coordinate vectors are exactly the complex
    vectors appearing in its alternating volume formula. -/
lemma complexify_axis (k : Fin n × Bool) :
    complexify (n := n) (fun j => if j = k then 1 else 0) = axis k := by
  rcases k with ⟨i,b⟩
  funext j
  cases b <;> by_cases h : j = i <;> simp [complexify, axis, h]

private lemma complexifyContinuous (m : ℕ) :
    Continuous (complexify (n := m)) := by
  refine continuous_pi fun i => ?_
  have hr : Continuous (fun p : RealCoord m => p (i,false)) := continuous_apply _
  have hi : Continuous (fun p : RealCoord m => p (i,true)) := continuous_apply _
  exact (Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul
      (continuous_const : Continuous (fun _ : RealCoord m => Complex.I)))

/-- The local Kähler condition consists precisely of the four geometric
    conditions on the chart, smoothness there, and the convention that
    the representative is extended by zero outside its domain. -/
theorem localKahler_iff_zeroExtended (D : Set (Coord n))
    (A : Coord n → Bilinear n) :
    LocalKahler D A ↔
      A = D.indicator A ∧ ContDiffOn ℝ ∞ A D ∧
      ∀ z ∈ D, (∀ a, A z a a = 0) ∧
        (∀ a b : Coord n, A z (Complex.I • a) (Complex.I • b) = A z a b) ∧
        (∀ a : Coord n, a ≠ 0 → 0 < A z a (Complex.I • a)) ∧
        ∀ a b c : Coord n, fderiv ℝ A z a b c + fderiv ℝ A z b c a +
          fderiv ℝ A z c a b = 0 := by
  classical
  constructor
  · rintro ⟨hs,ho,hk⟩
    refine ⟨?_,hs,hk⟩
    funext z
    by_cases hz : z ∈ D
    · simp [Set.indicator, hz]
    · simpa [Set.indicator, hz] using ho z hz
  · rintro ⟨he,hs,hk⟩
    refine ⟨hs,?_,hk⟩
    intro z hz
    simpa [Set.indicator, hz] using congrFun he z

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

/- NormalizedMabuchiPullback, lines 282–306 and 406–444.
   A CubicalCocycle is a real cochain on singular squares, vanishing
   on both kinds of degenerate square and satisfying the alternating
   six-face equation on continuous three-cubes. The oriented boundary
   tested by sides b is right minus left minus top plus bottom.
   Quantification over every b tests the entire formal boundary.

   The following equivalence expands both IsCycle and the evaluation
   of period at the identity. It separates the representative of the
   reference class from the condition on the varying form. The latter
   consists exactly of equality of integrals on every finite real
   cycle of smooth coordinate tiles. -/
theorem H0_iff_samePeriods (refForm B : Forms n Y) :
    H0 refForm B ↔
      Kahler refForm ∧ Kahler B ∧
      (∃ c : CubicalCocycle Y,
        ∀ (k : ℕ) (w : Fin k → ℝ) (S : Fin k → Tile n Y),
          (∀ b, (∑ i, w i * sides b (face (S i))) = 0) →
          (∑ i, w i * area refForm (S i)) =
            ∑ i, w i * c.val (face (S i))) ∧
      ∀ (k : ℕ) (w : Fin k → ℝ) (S : Fin k → Tile n Y),
        (∀ b, (∑ i, w i * sides b (face (S i))) = 0) →
        (∑ i, w i * area B (S i)) =
          ∑ i, w i * area refForm (S i) := by
  constructor
  · rintro ⟨hR,hB,c,hc,hb⟩
    refine ⟨hR,hB,⟨c,?_⟩,?_⟩
    · intro k w S hz
      exact hc k w S hz
    · intro k w S hz
      exact (hb k w S hz).trans (hc k w S hz).symm
  · rintro ⟨hR,hB,⟨c,hc⟩,he⟩
    have hrep : Represents refForm c := by
      intro k w S hz
      exact hc k w S hz
    refine ⟨hR,hB,c,hrep,?_⟩
    intro k w S hz
    exact (he k w S hz).trans (hrep k w S hz)

private lemma measurableExtension [BorelSpace Y]
    {U : Set (Coord n)} {F : Coord n → Y}
    (hU : IsOpen U) (hc : ContinuousOn F U)
    (b : Y) (hb : ∀ z ∉ U, F z = b) : Measurable F := by
  apply measurable_of_isOpen
  intro V hV
  have hO : IsOpen (U ∩ F ⁻¹' V) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    have h : ContinuousAt F z := hc.continuousAt (hU.mem_nhds hz.1)
    exact inter_mem (hU.mem_nhds hz.1) (h.tendsto (hV.mem_nhds hz.2))
  have hpre : F ⁻¹' V = (U ∩ F ⁻¹' V) ∪
      (Uᶜ ∩ (fun _ : Coord n => b) ⁻¹' V) := by
    ext z
    by_cases hz : z ∈ U
    · simp [hz]
    · simp [hz, hb z hz]
  rw [hpre]
  have hm : Measurable (fun _ : Coord n => b) := measurable_const
  exact hO.measurableSet.union
    (hU.measurableSet.compl.inter (hm hV.measurableSet))

/-- Every point belongs to an imported holomorphic Patch. Extending
    the inverse chart by its center supplies the required measurability
    without imposing an additional condition on the manifold. -/
theorem patchCover [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (y : Y) : ∃ c : Patch n Y, y ∈ c.param '' c.dom := by
  classical
  let e := chartAt (Coord n) y
  let F : Coord n → Y := fun z => if z ∈ e.target then e.symm z else y
  have hon (z : Coord n) (hz : z ∈ e.target) : F z = e.symm z := if_pos hz
  have him : F '' e.target = e.source := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hon z hz]
      exact e.map_target hz
    · intro hx
      exact ⟨e x, e.map_source hx, (hon _ (e.map_source hx)).trans (e.left_inv hx)⟩
  have hforward : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e e.source := by
    apply contMDiffOn_chart
  have hback : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e.symm e.target := by
    apply contMDiffOn_chart_symm
  have hF : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ F e.target := by
    apply hback.congr
    intro z hz
    simp [F, hz]
  have hm : Measurable F := measurableExtension (n := n) e.open_target
    hF.continuousOn y (fun _ hz => if_neg hz)
  let c : Patch n Y :=
    { dom := e.target
      param := F
      openDom := e.open_target
      openImage := by
        rw [him]
        exact e.open_source
      meas := hm.comp (complexifyContinuous n).measurable
      hol := by
        intro z hz
        exact (hF.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
      inverse := by
        refine ⟨e, ?_⟩
        intro z hz
        rw [hon z hz]
        exact ⟨e.right_inv hz, (hforward.contMDiffAt
          (e.open_source.mem_nhds (e.map_target hz))).mdifferentiableAt (by simp)⟩ }
  refine ⟨c, ?_⟩
  change y ∈ F '' e.target
  rw [him]
  exact mem_chart_source (Coord n) y

/-- Both inverse identities hold on the corresponding open sets. -/
lemma patchInverse (c : Patch n Y) :
    ∃ r : Y → Coord n,
      (∀ z ∈ c.dom, r (c.param z) = z) ∧
      ∀ y ∈ c.param '' c.dom, r y ∈ c.dom ∧ c.param (r y) = y ∧
        MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r y := by
  obtain ⟨r, hr⟩ := c.inverse
  refine ⟨r, fun z hz => (hr z hz).1, ?_⟩
  rintro y ⟨z,hz,rfl⟩
  obtain ⟨he,hd⟩ := hr z hz
  refine ⟨?_, congrArg c.param he, hd⟩
  rw [he]
  exact hz

/-- SmoothPotential is equivalent to ordinary chartwise smoothness.
    Its global continuity clause follows from coverage and the local
    inverse parametrizations. -/
theorem smoothPotential_iff_chartwise [BorelSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] (u : Y → ℝ) :
    SmoothPotential (n := n) u ↔
      ∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨continuous_iff_continuousAt.mpr ?_, h⟩
    intro y
    obtain ⟨c,hy⟩ := patchCover (n := n) y
    obtain ⟨r,_,hr⟩ := patchInverse c
    obtain ⟨hm,he,hd⟩ := hr y hy
    have hc : ContinuousAt (u ∘ c.param) (r y) :=
      (h c).continuousOn.continuousAt (c.openDom.mem_nhds hm)
    show Tendsto u (𝓝 y) (𝓝 (u y))
    intro V hV
    have hV' : V ∈ 𝓝 ((u ∘ c.param) (r y)) := by
      rw [Function.comp_apply, he]
      exact hV
    have ha : (u ∘ c.param) ⁻¹' V ∈ 𝓝 (r y) := hc.tendsto hV'
    have hb : r ⁻¹' ((u ∘ c.param) ⁻¹' V) ∈ 𝓝 y :=
      hd.continuousAt.tendsto ha
    change ∀ᶠ x in 𝓝 y, u x ∈ V
    filter_upwards [c.openImage.mem_nhds hy, hb] with x hx hxb
    change u (c.param (r x)) ∈ V at hxb
    rw [(hr x hx).2.1] at hxb
    exact hxb

/-- Construct the holomorphic transition on an overlap. The two
    evaluations of the top form agree after transporting all arguments
    by its real differential. This uses precisely the tensor law on
    that overlap and is independent of off-chart extensions. -/
theorem volumeOverlap [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (c d : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (hy : c.param z ∈ d.param '' d.dom) :
    ∃ g : Coord n → Coord n,
      g z ∈ d.dom ∧ DifferentiableAt ℂ g z ∧
      (∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) ∧
      ∀ om : Forms n Y,
        (∀ a b : Coord n, om c z a b =
          om d (g z) (fderiv ℝ g z a) (fderiv ℝ g z b)) →
        ∀ P : Coord n →L[ℝ] Coord n,
          volumeCoefficient (frameForm (om c z) P) =
          volumeCoefficient (frameForm (om d (g z)) ((fderiv ℝ g z).comp P)) := by
  obtain ⟨r,_,hr⟩ := patchInverse d
  let g : Coord n → Coord n := r ∘ c.param
  have hg : g z ∈ d.dom := (hr _ hy).1
  have hmd : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) g z :=
    (hr _ hy).2.2.comp z (c.hol z hz)
  have hd : DifferentiableAt ℂ g z := mdifferentiableAt_iff_differentiableAt.mp hmd
  have he : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x) := by
    have hmem : ∀ᶠ x in 𝓝 z, c.param x ∈ d.param '' d.dom :=
      (c.hol z hz).continuousAt.tendsto (d.openImage.mem_nhds hy)
    exact hmem.mono (fun x hx => (hr _ hx).2.1.symm)
  refine ⟨g, hg, hd, he, ?_⟩
  intro om hk P
  apply congrArg volumeCoefficient
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  exact hk (P a) (P b)

/-- Conversion from the imported Hessian convention to d(dᶜu)
    for dᶜu = -du ∘ J. -/
private lemma fullDDC (c : Patch n Y) (u : Y → ℝ) {z : Coord n}
    (hf : DifferentiableAt ℝ (fderiv ℝ (u ∘ c.param)) z) (a b : Coord n) :
    exteriorOne (dcOne (u ∘ c.param)) z a b = 2 * ddc u c z a b := by
  unfold exteriorOne
  rw [dcDerivative hf a b, dcDerivative hf b a]
  have scale (r s : ℝ) : (-r) - (-s) = 2 * ((s - r) / 2) := by ring
  exact scale _ _

/-- The full chartwise variation theorem uses only the geometric
    conditions on the open domains, the tensor transformation law,
    smooth spatial potentials and their prescribed velocity. Thus the
    identity applies to any choice of representatives outside the charts
    and requires no cohomological existence assumption. -/
theorem variationOnOpenCharts [BorelSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (T : Set ℝ) (om : ℝ → Forms n Y) (u : ℝ → Y → ℝ)
    (hcoeff : ∀ t ∈ T, ∀ c : Patch n Y,
      ContDiffOn ℝ ∞ (om t c) c.dom ∧
      ∀ z ∈ c.dom, (∀ a, om t c z a a = 0) ∧
        (∀ a b : Coord n, om t c z (Complex.I • a) (Complex.I • b) =
          om t c z a b) ∧
        (∀ a : Coord n, a ≠ 0 → 0 < om t c z a (Complex.I • a)) ∧
        ∀ a b d : Coord n, fderiv ℝ (om t c) z a b d +
          fderiv ℝ (om t c) z b d a + fderiv ℝ (om t c) z d a b = 0)
    (htrans : ∀ t ∈ T, ∀ (c d : Patch n Y) (z : Coord n)
      (g : Coord n → Coord n), z ∈ c.dom → g z ∈ d.dom →
      DifferentiableAt ℂ g z →
      (∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) →
      ∀ a b : Coord n, om t c z a b =
        om t d (g z) (fderiv ℝ g z a) (fderiv ℝ g z b))
    (hpot : ∀ t ∈ T, ∀ c : Patch n Y,
      ContDiffOn ℝ ∞ (u t ∘ c.param) c.dom)
    (hvel : ∀ t ∈ T, ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      ∀ a b : Coord n, HasDerivAt (fun s => om s c z a b)
        (2 * ddc (u t) c z a b) t) :
    (∀ y : Y, ∃ c : Patch n Y, y ∈ c.param '' c.dom) ∧
    (∀ (c d : Patch n Y) (z : Coord n), z ∈ c.dom →
      c.param z ∈ d.param '' d.dom →
      ∃ g : Coord n → Coord n,
        g z ∈ d.dom ∧ DifferentiableAt ℂ g z ∧
        (∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) ∧
        ∀ t ∈ T, ∀ P : Coord n →L[ℝ] Coord n,
          volumeCoefficient (frameForm (om t c z) P) =
          volumeCoefficient (frameForm (om t d (g z)) ((fderiv ℝ g z).comp P))) ∧
    ∀ t ∈ T, ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      let f := u t ∘ c.param
      let W := localGrad (om t c) f
      (∀ a b : Coord n, metricOf n (om t c z) a b = metricOf n (om t c z) b a) ∧
      metricOf n (om t c z) (W z) = fderiv ℝ f z ∧
      om t c z (W z) = dcOne f z ∧
      (∀ a b : Coord n, HasDerivAt (fun s => om s c z a b)
          (lieTwo (om t c) W z a b) t ∧
        lieTwo (om t c) W z a b = exteriorOne (dcOne f) z a b ∧
        lieTwo (om t c) W z a b = 2 * ddc (u t) c z a b) ∧
      HasDerivAt (fun s => volumeCoefficient (om s c z))
        (lieVolume (om t c) W z) t ∧
      ∀ P : Coord n →L[ℝ] Coord n,
        HasDerivAt (fun s => volumeCoefficient (frameForm (om s c z) P))
          (lieVolumeInFrame (om t c) W z P) t := by
  refine ⟨fun y => patchCover (n := n) y, ?_, ?_⟩
  · intro c d z hz hy
    obtain ⟨g,hg,hd,he,hvol⟩ := volumeOverlap c d z hz hy
    exact ⟨g,hg,hd,he,fun t ht => hvol (om t)
      (htrans t ht c d z g hz hg hd he)⟩
  · intro t ht c z hz
    let A := om t c
    let f := u t ∘ c.param
    have hk := hcoeff t ht c
    have hn : c.dom ∈ 𝓝 z := c.openDom.mem_nhds hz
    have ha : DifferentiableAt ℝ A z :=
      (hk.1.contDiffAt hn).differentiableAt (by simp)
    have hsf : ContDiffAt ℝ ∞ f z := (hpot t ht c).contDiffAt hn
    have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hsf.fderiv_right (by simp)
    have hf : DifferentiableAt ℝ (fderiv ℝ f) z := hdf.differentiableAt (by simp)
    have halt : ∀ᶠ y in 𝓝 z, ∀ v, A y v v = 0 := by
      filter_upwards [hn] with y hy
      exact (hk.2 y hy).1
    have hpos : ∀ᶠ y in 𝓝 z, ∀ v, v ≠ 0 → 0 < A y v (Complex.I • v) := by
      filter_upwards [hn] with y hy
      exact (hk.2 y hy).2.2.1
    have hv (a b : Coord n) : HasDerivAt (fun s => om s c z a b)
        (exteriorOne (dcOne f) z a b) t := by
      have h := hvel t ht c z hz a b
      rw [← fullDDC c (u t) hf a b] at h
      exact h
    obtain ⟨hsym,hgrad,hiota,hform,hvol,hframe⟩ :=
      variationAt (fun s => om s c) f t z ha hf halt
        (hk.2 z hz).2.1 hpos (hk.2 z hz).2.2.2 hv
    refine ⟨hsym,hgrad,hiota,?_,hvol,hframe⟩
    intro a b
    exact ⟨(hform a b).1, (hform a b).2,
      (hform a b).2.trans (fullDDC c (u t) hf a b)⟩

/- The imported coordinateVolume uses the positive density of
   volumeCoefficient with respect to the real coordinate measure.
   The imported dV glues these chart measures and is the measure in
   the normalization integral. As in the paper, the volume variation
   is an identity of smooth top forms. Evaluating it in every chart
   and on every real linear frame gives the asserted tensor identity.

   The normalization fixes the additive freedom of a potential. The
   preceding theorem explains why neither this choice nor the fixed
   periods enter the local differentiation argument. -/

/-- Variation of Kähler volume along the gradient of the normalized
    velocity potential, the auxiliary step for the Mabuchi connection.

    For a smooth curve in the reference Kähler class, the conclusions
    give chart coverage and the change of coordinates of the volume,
    followed by the symmetric metric, its gradient pairing,
    ι_W ω = dᶜu, ∂ₜω = ℒ_W ω = ddᶜu and ∂ₜ(ωⁿ/n!) = ℒ_W(ωⁿ/n!).
    The final assertion evaluates the last equality on all real frames.
    HasDerivAt supplies existence of each indicated time derivative. -/
theorem variationOfKahlerVolume [T2Space Y] [CompactSpace Y] [BorelSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (T : Set ℝ) (omRef : Forms n Y) (om : ℝ → Forms n Y) (u : ℝ → Y → ℝ)
    (hclass : ∀ t ∈ T, H0 omRef (om t))
    (_hcurve : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => om p.1 c p.2) (Set.prod T c.dom))
    (hpot : ∀ t ∈ T, SmoothPotential (n := n) (u t))
    (_hmean : ∀ t ∈ T, (∫ y, u t y ∂(dV (om t))) = 0)
    (hvel : ∀ t ∈ T, ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      ∀ a b : Coord n, HasDerivAt (fun s => om s c z a b)
        (2 * ddc (u t) c z a b) t) :
    (∀ y : Y, ∃ c : Patch n Y, y ∈ c.param '' c.dom) ∧
    (∀ (c d : Patch n Y) (z : Coord n), z ∈ c.dom →
      c.param z ∈ d.param '' d.dom →
      ∃ g : Coord n → Coord n,
        g z ∈ d.dom ∧ DifferentiableAt ℂ g z ∧
        (∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) ∧
        ∀ t ∈ T, ∀ P : Coord n →L[ℝ] Coord n,
          volumeCoefficient (frameForm (om t c z) P) =
          volumeCoefficient (frameForm (om t d (g z)) ((fderiv ℝ g z).comp P))) ∧
    ∀ t ∈ T, ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      let f := u t ∘ c.param
      let W := localGrad (om t c) f
      (∀ a b : Coord n, metricOf n (om t c z) a b = metricOf n (om t c z) b a) ∧
      metricOf n (om t c z) (W z) = fderiv ℝ f z ∧
      om t c z (W z) = dcOne f z ∧
      (∀ a b : Coord n, HasDerivAt (fun s => om s c z a b)
          (lieTwo (om t c) W z a b) t ∧
        lieTwo (om t c) W z a b = exteriorOne (dcOne f) z a b ∧
        lieTwo (om t c) W z a b = 2 * ddc (u t) c z a b) ∧
      HasDerivAt (fun s => volumeCoefficient (om s c z))
        (lieVolume (om t c) W z) t ∧
      ∀ P : Coord n →L[ℝ] Coord n,
        HasDerivAt (fun s => volumeCoefficient (frameForm (om s c z) P))
          (lieVolumeInFrame (om t c) W z P) t := by
  have hK (t : ℝ) (ht : t ∈ T) : Kahler (om t) :=
    ((H0_iff_samePeriods omRef (om t)).mp (hclass t ht)).2.1
  refine variationOnOpenCharts T om u ?_ ?_ ?_ hvel
  · intro t ht c
    exact ((localKahler_iff_zeroExtended c.dom (om t c)).mp ((hK t ht).1 c)).2
  · intro t ht
    exact (hK t ht).2
  · intro t ht
    exact (smoothPotential_iff_chartwise (n := n) (u t)).mp (hpot t ht)

end NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

end