import NonlinearBKNMorphism.Geometry.HiggsBundles.CompatibleConnectionProjection
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.RelativeHolomorphicityAndCurvature
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

open Filter
open Complex (I)
open scoped Manifold ContDiff Topology
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection (induced realization)

namespace NzLean.NonlinearHarmonicMetrics.VerticalBracketCurvatureSign

/- Nonlinear Higgs bundles, Definition 5.3, line 1845, the sign in the
curvature correspondence. A complexified real tangent vector is represented
by its real and imaginary parts. Both derivatives and brackets below are
computed in manifold charts. The forward clause of realization supplies
the action of the induced almost complex structure. -/

def timesI (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] : F →L[ℝ] F :=
  (I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ

section Complexification

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chain rule evaluated on a tangent vector. -/
private lemma chain_eval {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {g : E → R} {D : E →L[ℝ] R} {x : E}
    {f : R → F} {L : R →L[ℝ] F}
    (hg : HasFDerivAt g D x) (hf : HasFDerivAt f L (g x)) (u : E) :
    fderiv ℝ (f ∘ g) x u = L (D u) := by
  have hc := hf.comp x hg
  exact congrArg (fun M : E →L[ℝ] F => M u) hc.fderiv

/-- Differentiate a vanishing contraction by splitting the derivative of
joint evaluation into the base and vector directions. -/
private lemma differentiate_zero {R : Type}
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (b : E → R →L[ℝ] F) {X : E → R} {x : E}
    (hb : DifferentiableAt ℝ (fun z : E × R => b z.1 z.2) (x, X x))
    (hX : DifferentiableAt ℝ X x)
    (h0 : ∀ᶠ z in 𝓝 x, b z (X z) = 0) (u : E) :
    fderiv ℝ (fun z => b z (X x)) x u = -b x (fderiv ℝ X x u) := by
  let f := fun z : E × R => b z.1 z.2
  let L := fderiv ℝ f (x, X x)
  have hf : HasFDerivAt f L (x, X x) := hb.hasFDerivAt
  have he : (fun z => b z (X z)) =ᶠ[𝓝 x] (fun _ => (0 : F)) := h0
  have hw : fderiv ℝ (fun z => b z (X z)) x u = L (u, fderiv ℝ X x u) := by
    have hg := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hX.hasFDerivAt
    have hc := chain_eval hg hf u
    exact hc
  rw [he.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : F) x).fderiv] at hw
  have h₁ : fderiv ℝ (fun z => b z (X x)) x u = L (u, 0) := by
    have hg := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (X x) x)
    have hc := chain_eval hg hf u
    exact hc
  have h₂ : fderiv ℝ (b x) (X x) (fderiv ℝ X x u) =
      L (0, fderiv ℝ X x u) := by
    have hg := (hasFDerivAt_const (𝕜 := ℝ) x (X x)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (X x))
    have hc := chain_eval hg hf (fderiv ℝ X x u)
    exact hc
  rw [(b x).fderiv] at h₂
  rw [← sub_eq_zero, sub_neg_eq_add, h₁, h₂, ← map_add]
  change L (u + 0, 0 + fderiv ℝ X x u) = 0
  rw [add_zero, zero_add]
  exact hw.symm

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- Complex-linear extension of a real-linear map into a complex space. -/
def extendOne (a : E →L[ℝ] F) : (E × E) →L[ℝ] F :=
  a.comp (ContinuousLinearMap.fst ℝ E E) +
    (timesI F).comp (a.comp (ContinuousLinearMap.snd ℝ E E))

def rotatePair (u : E × E) : E × E := (-u.2, u.1)

private lemma extend_rotate (a : E →L[ℝ] F) (u : E × E) :
    extendOne a (rotatePair u) = I • extendOne a u := by
  change a (-u.2) + I • a u.1 = I • (a u.1 + I • a u.2)
  rw [map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

/-- The negative i eigenspace of the complexification of J. -/
def Is01 (J : E →L[ℝ] E) (u : E × E) : Prop :=
  J u.1 = u.2 ∧ J u.2 = -u.1

/-- The projector (1 - iJ)/2 on the complexified tangent space. -/
def part10 (J : E →L[ℝ] E) (u : E × E) : E × E :=
  ((2 : ℝ)⁻¹ • (u.1 + J u.2), (2 : ℝ)⁻¹ • (u.2 - J u.1))

def part01 (J : E →L[ℝ] E) (u : E × E) : E × E := u - part10 J u

private lemma part01_fixed {J : E →L[ℝ] E} {u : E × E} (hu : Is01 J u) :
    part01 J u = u := by
  unfold Is01 at hu
  have hz : part10 J u = 0 := by
    change part10 J u = ((0 : E), (0 : E))
    simp only [part10, hu.1, hu.2, add_neg_cancel, sub_self, smul_zero]
  rw [part01, hz, sub_zero]

private lemma kills01 {J : E →L[ℝ] E} {D : E →L[ℝ] F}
    (hD : ∀ v, D (J v) = I • D v) {u : E × E} (hu : Is01 J u) :
    extendOne D u = 0 := by
  unfold Is01 at hu
  change D u.1 + I • D u.2 = 0
  rw [← hu.1, hD, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

private lemma vertical_of_zero {J : E →L[ℝ] E} {D : E →L[ℝ] F}
    (hD : ∀ v, D (J v) = I • D v) {u : E × E}
    (hu : extendOne D u = 0) :
    D (part10 J u).1 = 0 ∧ D (part10 J u).2 = 0 := by
  change D u.1 + I • D u.2 = 0 at hu
  have hk : I • D u.1 = D u.2 := by
    have hh := congrArg (fun v : F => I • v) hu
    change I • (D u.1 + I • D u.2) = I • (0 : F) at hh
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at hh
    rw [← sub_eq_zero, sub_eq_add_neg]
    exact hh
  constructor
  · change D ((2 : ℝ)⁻¹ • (u.1 + J u.2)) = 0
    rw [map_smul, map_add, hD, hu, smul_zero]
  · change D ((2 : ℝ)⁻¹ • (u.2 - J u.1)) = 0
    rw [map_smul, map_sub, hD, hk, sub_self, smul_zero]

private lemma eval_part10 {J : E →L[ℝ] E} {D : E →L[ℝ] F}
    (hD : ∀ v, D (J v) = I • D v) (u : E × E) :
    extendOne D (part10 J u) = extendOne D u := by
  let r : ℝ := (2 : ℝ)⁻¹
  have hi (v : F) : I • (r • v) = r • (I • v) :=
    map_smul (timesI F) r v
  change D (r • (u.1 + J u.2)) + I • D (r • (u.2 - J u.1)) =
    D u.1 + I • D u.2
  rw [map_smul, map_smul, map_add, map_sub, hD, hD, hi, ← smul_add,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    add_comm (I • D u.2) (D u.1), ← two_smul ℝ]
  exact inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) _

/-- Directional differentiation of a pair of real coefficient functions,
extended in the differentiating vector by complex linearity. -/
def fieldDerivative (X : E → E × E) (x : E) (u : E × E) : E × E :=
  fderiv ℝ X x u.1 + rotatePair (fderiv ℝ X x u.2)

/-- In coordinates the Lie bracket is DY(X) - DX(Y). Differentiating
the two real components together implements its complex bilinear extension. -/
def bracketIn (X Y : E → E × E) (x : E) : E × E :=
  fieldDerivative Y x (X x) - fieldDerivative X x (Y x)

/-- Differentiate a one-form coefficient with its argument held fixed. -/
def coefficientD (a : E → E →L[ℝ] F) (x : E) (u v : E × E) : F :=
  fderiv ℝ (fun z => extendOne (a z) v) x u.1 +
    I • fderiv ℝ (fun z => extendOne (a z) v) x u.2

/-- Antisymmetrization of the coefficient derivative is the exterior
 derivative in a coordinate chart, extended in both arguments. -/
def exteriorC (a : E → E →L[ℝ] F) (x : E) (u v : E × E) : F :=
  coefficientD a x u v - coefficientD a x v u

private lemma joint_extend {a : E → E →L[ℝ] F} {x : E}
    (ha : ∀ v : E, DifferentiableAt ℝ (fun z : E × E => a z.1 z.2) (x, v))
    (v : E × E) :
    DifferentiableAt ℝ (fun z : E × (E × E) => extendOne (a z.1) z.2) (x, v) := by
  let i := ContinuousLinearMap.fst ℝ E (E × E)
  let k := ContinuousLinearMap.snd ℝ E (E × E)
  let j := (ContinuousLinearMap.fst ℝ E E).comp k
  let l := (ContinuousLinearMap.snd ℝ E E).comp k
  have h₁ : DifferentiableAt ℝ (fun z : E × (E × E) => (z.1, z.2.1)) (x, v) :=
    i.differentiableAt.prodMk j.differentiableAt
  have h₂ : DifferentiableAt ℝ (fun z : E × (E × E) => (z.1, z.2.2)) (x, v) :=
    i.differentiableAt.prodMk l.differentiableAt
  exact ((ha v.1).comp (x, v) h₁).add
    ((timesI F).differentiableAt.comp (x, v) ((ha v.2).comp (x, v) h₂))

private lemma coefficient_of_zero {a : E → E →L[ℝ] F} {x : E}
    {X : E → E × E}
    (ha : ∀ v : E, DifferentiableAt ℝ (fun z : E × E => a z.1 z.2) (x, v))
    (hX : DifferentiableAt ℝ X x)
    (h0 : ∀ᶠ z in 𝓝 x, extendOne (a z) (X z) = 0) (u : E × E) :
    coefficientD a x u (X x) = -extendOne (a x) (fieldDerivative X x u) := by
  have h (r : E) : fderiv ℝ (fun z => extendOne (a z) (X x)) x r =
      -extendOne (a x) (fderiv ℝ X x r) :=
    differentiate_zero (fun z => extendOne (a z)) (X := X) (x := x)
      (joint_extend (a := a) ha (X x)) hX h0 r
  unfold coefficientD fieldDerivative
  rw [h, h, map_add, extend_rotate, smul_neg]
  abel

/-- Cartan's exterior derivative formula on two annihilated fields,
proved by differentiating the two vanishing contractions. -/
private lemma exterior_of_zero {a : E → E →L[ℝ] F} {x : E}
    {X Y : E → E × E}
    (ha : ∀ v : E, DifferentiableAt ℝ (fun z : E × E => a z.1 z.2) (x, v))
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hu : ∀ᶠ z in 𝓝 x, extendOne (a z) (X z) = 0)
    (hv : ∀ᶠ z in 𝓝 x, extendOne (a z) (Y z) = 0) :
    exteriorC a x (X x) (Y x) = -extendOne (a x) (bracketIn X Y x) := by
  unfold exteriorC bracketIn
  rw [coefficient_of_zero (a := a) ha hY hv,
    coefficient_of_zero (a := a) ha hX hu, map_sub]
  abel

/-- If both fields annihilate a smooth complex-valued coordinate map,
their bracket does too. Symmetry of the second derivative cancels the
second-order terms in the two differentiations. -/
private lemma bracket_on_coordinates {f : E → F} {x : E} {X Y : E → E × E}
    (hf : ContDiffAt ℝ ∞ f x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hu : ∀ᶠ z in 𝓝 x, extendOne (fderiv ℝ f z) (X z) = 0)
    (hv : ∀ᶠ z in 𝓝 x, extendOne (fderiv ℝ f z) (Y z) = 0) :
    extendOne (fderiv ℝ f x) (bracketIn X Y x) = 0 := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := h₁.differentiableAt (by simp)
  have ha (v : E) : DifferentiableAt ℝ
      (fun z : E × E => fderiv ℝ f z.1 z.2) (x, v) := by
    have hfst : DifferentiableAt ℝ (Prod.fst : E × E → E) (x, v) :=
      (ContinuousLinearMap.fst ℝ E E).differentiableAt
    have hsnd : DifferentiableAt ℝ (Prod.snd : E × E → E) (x, v) :=
      (ContinuousLinearMap.snd ℝ E E).differentiableAt
    have hproj := hd.comp (x, v) hfst
    exact hproj.clm_apply hsnd
  have hs (r s : E) : fderiv ℝ (fderiv ℝ f) x r s =
      fderiv ℝ (fderiv ℝ f) x s r :=
    hf.isSymmSndFDerivAt (by simp) r s
  have he (r : E) (v : E × E) :
      fderiv ℝ (fun z => extendOne (fderiv ℝ f z) v) x r =
        fderiv ℝ (fderiv ℝ f) x r v.1 + I • fderiv ℝ (fderiv ℝ f) x r v.2 := by
    let L : (E →L[ℝ] F) →L[ℝ] F :=
      ContinuousLinearMap.apply ℝ F v.1 +
        (timesI F).comp (ContinuousLinearMap.apply ℝ F v.2)
    have hc := chain_eval hd.hasFDerivAt L.hasFDerivAt r
    exact hc
  have hz (u v : E × E) : exteriorC (fderiv ℝ f) x u v = 0 := by
    simp only [exteriorC, coefficientD, he, smul_add]
    rw [hs v.1 u.1, hs v.1 u.2, hs v.2 u.1, hs v.2 u.2]
    abel
  have h := exterior_of_zero (a := fderiv ℝ f) ha hX hY hu hv
  rw [hz] at h
  simpa only [neg_eq_zero] using h.symm

end Complexification

section Charts

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

private lemma preferred_derivative {f : M → N} {p : M} {D : E →L[ℝ] F}
    (h : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,F) f p D) :
    fderiv ℝ (fun w : E => chartAt F (f p) (f ((chartAt E p).symm w)))
      (chartAt E p p) = D := by
  exact (h.2.hasFDerivAt (Filter.mem_of_superset Filter.univ_mem
    (fun w _ => ⟨w, rfl⟩))).fderiv

end Charts

section Fields

variable {T P : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace P] [ChartedSpace T P]

/-- The two real components of a field in the preferred chart at p. -/
def coordinateField (p : P) (X : P → T × T) (w : T) : T × T :=
  let q := (chartAt T p).symm w
  let D := tangentD ℝ T T (chartAt T p) q
  (D (X q).1, D (X q).2)

/-- The complexified Lie bracket in the tangent model at p. -/
def lieCAt (p : P) (X Y : P → T × T) : T × T :=
  bracketIn (coordinateField p X) (coordinateField p Y) (chartAt T p p)

variable [IsManifold 𝓘(ℝ,T) ∞ P]

private lemma backD {p : P} {w : T} (hw : w ∈ (chartAt T p).target) :
    MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,T) (chartAt T p).symm w := by
  have h : ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) ∞
      (chartAt T p).symm (chartAt T p).target := by
    apply contMDiffOn_chart_symm
  exact (h.contMDiffAt ((chartAt T p).open_target.mem_nhds hw)).mdifferentiableAt
    (by simp)

private lemma back_center (p : P) :
    tangentD ℝ T T (chartAt T p).symm (chartAt T p p) =
      ContinuousLinearMap.id ℝ T := by
  let e := chartAt T p
  let x := e p
  have hx : x ∈ e.target := e.map_source (mem_chart_source T p)
  have hd := preferred_derivative (backD (p := p) (w := x) hx).hasMFDerivAt
  change fderiv ℝ (fun w : T => chartAt T (e.symm x) (e.symm w)) x =
    tangentD ℝ T T e.symm x at hd
  have hi : e.symm x = p := e.left_inv (mem_chart_source T p)
  rw [hi] at hd
  have he : (fun w : T => chartAt T p (e.symm w)) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with w hw
    exact e.right_inv hw
  rw [he.fderiv_eq, (hasFDerivAt_id (𝕜 := ℝ) x).fderiv] at hd
  exact hd.symm

/- The inverse identity is needed off the center as well, since the
vanishing equations for local fields hold on a neighborhood. -/
private lemma back_forward {p : P} {w : T} (hw : w ∈ (chartAt T p).target)
    (v : T) :
    tangentD ℝ T T (chartAt T p).symm w
      (tangentD ℝ T T (chartAt T p) ((chartAt T p).symm w) v) = v := by
  let e := chartAt T p
  let y := e.symm w
  have hy : y ∈ e.source := e.map_target hw
  have h : ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (chartAt T p) (chartAt T p).source := by
    apply contMDiffOn_chart
  have f := (h.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have g := backD (p := p) (w := e y) (e.map_source hy)
  let c := chartAt T y
  let x := c y
  have hx : x ∈ c.target := c.map_source (mem_chart_source T y)
  have d : fderiv ℝ (fun z : T => chartAt T (e.symm (e y))
      (e.symm (e (c.symm z)))) x v =
      tangentD ℝ T T e.symm (e y) (tangentD ℝ T T e y v) :=
    congrArg (fun M : T →L[ℝ] T => M v)
      (preferred_derivative (g.hasMFDerivAt.comp y f.hasMFDerivAt))
  have ey : e y = w := e.right_inv hw
  rw [e.left_inv hy, ey] at d
  have hc := (backD (p := y) (w := x) hx).continuousAt
  have hn : ∀ᶠ q in 𝓝 (c.symm x), q ∈ e.source := by
    rw [show c.symm x = y from c.left_inv (mem_chart_source T y)]
    exact e.open_source.mem_nhds hy
  have he : (fun z : T => chartAt T y (e.symm (e (c.symm z)))) =ᶠ[𝓝 x] id := by
    filter_upwards [hc.tendsto.eventually hn, c.open_target.mem_nhds hx] with z hz hzc
    change chartAt T y (e.symm (e (c.symm z))) = z
    rw [e.left_inv hz]
    exact c.right_inv hzc
  rw [he.fderiv_eq, (hasFDerivAt_id (𝕜 := ℝ) x).fderiv] at d
  exact d.symm

private lemma field_center (p : P) (X : P → T × T) :
    coordinateField p X (chartAt T p p) = X p := by
  have hi := (chartAt T p).left_inv (mem_chart_source T p)
  have ht := (chartAt T p).map_source (mem_chart_source T p)
  have h (v : T) : tangentD ℝ T T (chartAt T p) p v = v := by
    have hv := back_forward (p := p) (w := chartAt T p p) ht v
    rw [back_center (T := T) p, hi] at hv
    exact hv
  simp only [coordinateField, hi, h]

end Fields

section HolomorphicCoordinates

variable {B S : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) ∞ S]

/-- A holomorphic base chart has complex-linear differential also when
used as a map between the underlying real manifolds. -/
private lemma chart_real_derivative {s y : S} (hy : y ∈ (chartAt B s).source) :
    HasMFDerivAt 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B s) y
      ((tangentD ℂ B B (chartAt B s) y).restrictScalars ℝ) := by
  have h : ContMDiffOn 𝓘(ℂ,B) 𝓘(ℂ,B) ∞ (chartAt B s) (chartAt B s).source := by
    apply contMDiffOn_chart
  have hd := (h.contMDiffAt ((chartAt B s).open_source.mem_nhds hy)).mdifferentiableAt
    (by simp)
  have hc : HasFDerivAt
      (fun w : B => chartAt B s ((chartAt B y).symm w))
      (tangentD ℂ B B (chartAt B s) y) (chartAt B y y) :=
    hd.hasMFDerivAt.2.hasFDerivAt (Filter.mem_of_superset Filter.univ_mem
      (fun w _ => ⟨w, rfl⟩))
  exact ⟨hd.continuousAt, (hc.restrictScalars ℝ).hasFDerivWithinAt⟩

end HolomorphicCoordinates

section GroupBracket

variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- Coordinate expression of the left-invariant vector field generated
by a tangent vector at the identity of the complex structure group. -/
def leftField (H : Type) [Group H] [TopologicalSpace H] [ChartedSpace L H]
    (a z : L) : L :=
  let c := chartAt L (1 : H)
  fderiv ℂ (fun w : L => c (c.symm z * c.symm w)) (c 1) a

/-- Lie algebra bracket obtained by bracketing left-invariant fields at
one, in the preferred tangent model of the group. -/
def groupBracket (H : Type) [Group H] [TopologicalSpace H] [ChartedSpace L H]
    (a b : L) : L :=
  VectorField.lieBracket ℂ (leftField H a) (leftField H b) (chartAt L (1 : H) 1)

end GroupBracket

section PrincipalBundle

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]

variable {π : PrincipalAtlas ℝ B L T S H P}

/-- Pullback of the connection form by the inverse total-space chart. -/
def connectionChart (A : PrincipalConnection π) (p : P) (w : T) : T →L[ℝ] L :=
  (A.form ((chartAt T p).symm w)).comp (tangentD ℝ T T (chartAt T p).symm w)

private lemma connection_center [IsManifold 𝓘(ℝ,T) ∞ P]
    (A : PrincipalConnection π) (p : P) :
    connectionChart A p (chartAt T p p) = A.form p := by
  apply ContinuousLinearMap.ext
  intro v
  change A.form ((chartAt T p).symm (chartAt T p p))
    (tangentD ℝ T T (chartAt T p).symm (chartAt T p p) v) = A.form p v
  rw [(chartAt T p).left_inv (mem_chart_source T p), back_center (T := T) p]
  rfl

/-- Kernel of the complexified differential of the bundle projection. -/
def VerticalAt (b : PrincipalAtlas ℝ B L T S H P) (p : P) (u : T × T) : Prop :=
  tangentD ℝ T B b.proj p u.1 = 0 ∧ tangentD ℝ T B b.proj p u.2 = 0

private def projectionChart (b : PrincipalAtlas ℝ B L T S H P) (p : P) (w : T) : B :=
  chartAt B (b.proj p) (b.proj ((chartAt T p).symm w))

private lemma projection_derivative
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [IsManifold 𝓘(ℂ,B) ∞ S] [IsManifold 𝓘(ℝ,T) ∞ P]
    (p : P) {w : T}
    (hw : w ∈ (chartAt T p).target)
    (hy : π.proj ((chartAt T p).symm w) ∈ (chartAt B (π.proj p)).source)
    (v : T) :
    fderiv ℝ (projectionChart π p) w v =
      tangentD ℂ B B (chartAt B (π.proj p)) (π.proj ((chartAt T p).symm w))
        (tangentD ℝ T B π.proj ((chartAt T p).symm w)
          (tangentD ℝ T T (chartAt T p).symm w v)) := by
  have hb := (backD (p := p) (w := w) hw).hasMFDerivAt
  have hp := ((π.regularProj ((chartAt T p).symm w)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hc := chart_real_derivative (s := π.proj p)
    (y := π.proj ((chartAt T p).symm w)) hy
  exact congrArg (fun D : T →L[ℝ] B => D v)
    (preferred_derivative (hc.comp w (hp.comp w hb)))

variable [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [IsManifold 𝓘(ℂ,B) ∞ S] [LieGroup 𝓘(ℂ,L) ∞ H]
  [IsManifold 𝓘(ℝ,T) ∞ P]

/-- The full curvature dA + [A,A]/2 on complexified tangent vectors.
The two terms of the graded bracket are retained explicitly. -/
def connectionCurvature (A : PrincipalConnection π) (p : P) (u v : T × T) : L :=
  let a := extendOne (A.form p) u
  let b := extendOne (A.form p) v
  exteriorC (connectionChart A p) (chartAt T p p) u v +
    (2 : ℂ)⁻¹ • (groupBracket H a b - groupBracket H b a)

/-- The antiholomorphic curvature component is obtained by projecting
both complexified input vectors onto the negative i eigenspace. -/
def curvature02 (A : PrincipalConnection π) (p : P) (u v : T × T) : L :=
  connectionCurvature A p (part01 (induced A p) u) (part01 (induced A p) v)

/-- Local smooth fields are represented by arbitrary extensions outside
their neighborhoods of definition. Only the germs at p enter the proof. -/
def LocalSmooth01 (A : PrincipalConnection π) (p : P) (U : P → T × T) : Prop :=
  (∀ᶠ w in 𝓝 (chartAt T p p), ContDiffAt ℝ ∞ (coordinateField p U) w) ∧
  (∀ᶠ q in 𝓝 p, Is01 (induced A q) (U q))

/-- Both the projection and the connection form intertwine the induced
almost complex structure with multiplication by i. -/
private lemma intertwines (A : PrincipalConnection π) (p : P) (v : T) :
    tangentD ℝ T B π.proj p (induced A p v) = I • tangentD ℝ T B π.proj p v ∧
      A.form p (induced A p v) = I • A.form p v := by
  let D := tangentD ℝ T B π.proj p
  let K := tangentD ℝ L T (fun g : H => π.act (p, g)) (1 : H)
  have hk (a : L) : D (K a) = 0 := by
    have h : A.horizontal p (D (K a)) + K (A.form p (K a)) = K a :=
      A.decompose p (K a)
    have hr : A.form p (K a) = a := A.reproduces p a
    rw [hr] at h
    have hz : A.horizontal p (D (K a)) = 0 :=
      add_right_cancel (h.trans (zero_add (K a)).symm)
    calc
      D (K a) = D (A.horizontal p (D (K a))) := (A.splits p (D (K a))).symm
      _ = 0 := by rw [hz, map_zero]
  have hj : induced A p v = A.horizontal p (I • D v) + K (I • A.form p v) := by
    calc
      induced A p v = induced A p (A.horizontal p (D v) + K (A.form p v)) :=
        congrArg (fun w : T => induced A p w) (A.decompose p v).symm
      _ = A.horizontal p (I • D v) + K (I • A.form p v) :=
        ((realization π).1 A).1 p (D v) (A.form p v)
  constructor
  · change D (induced A p v) = I • D v
    rw [hj, map_add, hk, add_zero]
    exact A.splits p _
  · rw [hj, map_add, A.kills, zero_add]
    exact A.reproduces p _

/-- On a neighborhood, an antiholomorphic field annihilates both the
connection form and the pulled-back holomorphic base coordinates. -/
private lemma annihilates_near (A : PrincipalConnection π) (p : P) (U : P → T × T)
    (hu : ∀ᶠ y in 𝓝 p, Is01 (induced A y) (U y)) :
    (∀ᶠ z in 𝓝 (chartAt T p p),
      extendOne (connectionChart A p z) (coordinateField p U z) = 0) ∧
    (∀ᶠ z in 𝓝 (chartAt T p p),
      extendOne (fderiv ℝ (projectionChart π p) z) (coordinateField p U z) = 0) := by
  let e := chartAt T p
  let x := e p
  have hx : x ∈ e.target := e.map_source (mem_chart_source T p)
  have ht : Tendsto e.symm (𝓝 x) (𝓝 p) := by
    have h : Tendsto e.symm (𝓝 x) (𝓝 (e.symm x)) :=
      (backD (p := p) (w := x) hx).continuousAt.tendsto
    rw [show e.symm x = p from e.left_inv (mem_chart_source T p)] at h
    exact h
  have hbase : ∀ᶠ s in 𝓝 (π.proj p), s ∈ (chartAt B (π.proj p)).source :=
    (chartAt B (π.proj p)).open_source.mem_nhds (mem_chart_source B _)
  have hy := (π.regularProj p).continuousAt.tendsto.eventually hbase
  have hall : ∀ᶠ z in 𝓝 x,
      extendOne (connectionChart A p z) (coordinateField p U z) = 0 ∧
      extendOne (fderiv ℝ (projectionChart π p) z) (coordinateField p U z) = 0 := by
    filter_upwards [e.open_target.mem_nhds hx, ht.eventually hu, ht.eventually hy]
      with z hz hzU hzB
    let q := e.symm z
    let K := tangentD ℝ T T e.symm z
    let Z := coordinateField p U z
    have heq : (K Z.1, K Z.2) = U q := by
      simp only [K, Z, q, e, coordinateField, back_forward (p := p) (w := z) hz]
    have ha : Is01 (induced A q) (K Z.1, K Z.2) := by
      rw [heq]
      exact hzU
    constructor
    · have hzero : extendOne (A.form q) (K Z.1, K Z.2) = 0 :=
        kills01 (D := A.form q) (J := induced A q)
          (fun v => (intertwines A q v).2) ha
      exact hzero
    · let D := tangentD ℝ T B π.proj q
      let R := tangentD ℂ B B (chartAt B (π.proj p)) (π.proj q)
      have hv : extendOne D (K Z.1, K Z.2) = 0 :=
        kills01 (D := D) (J := induced A q) (fun v => (intertwines A q v).1) ha
      have hd (v : T) : fderiv ℝ (projectionChart π p) z v = R (D (K v)) :=
        projection_derivative (π := π) p hz hzB v
      have hr := congrArg (fun b : B => R b) hv
      change R (D (K Z.1) + I • D (K Z.2)) = R 0 at hr
      rw [map_add, map_smul, map_zero] at hr
      change fderiv ℝ (projectionChart π p) z Z.1 +
        I • fderiv ℝ (projectionChart π p) z Z.2 = 0
      rw [hd, hd]
      exact hr
  exact ⟨hall.mono (fun _ h => h.1), hall.mono (fun _ h => h.2)⟩

/-- The vertical bracket sign used in Definition 5.3. At every point of
the common domain of local smooth (0,1) fields, their (1,0) bracket is
vertical and its connection value is the negative of the (0,2) curvature. -/
lemma negativeVerticalBracket (π : PrincipalAtlas ℝ B L T S H P)
    (A : PrincipalConnection π) (p : P) (U V : P → T × T)
    (hU : LocalSmooth01 A p U) (hV : LocalSmooth01 A p V) :
    VerticalAt π p (part10 (induced A p) (lieCAt p U V)) ∧
      curvature02 A p (U p) (V p) =
        -extendOne (A.form p) (part10 (induced A p) (lieCAt p U V)) := by
  unfold LocalSmooth01 at hU hV
  have hX : DifferentiableAt ℝ (coordinateField p U) (chartAt T p p) :=
    hU.1.self_of_nhds.differentiableAt (by simp)
  have hY : DifferentiableAt ℝ (coordinateField p V) (chartAt T p p) :=
    hV.1.self_of_nhds.differentiableAt (by simp)
  obtain ⟨huA, huπ⟩ := annihilates_near A p U hU.2
  obtain ⟨hvA, hvπ⟩ := annihilates_near A p V hV.2
  have hp : ContDiffAt ℝ ∞ (projectionChart π p) (chartAt T p p) :=
    (contMDiffAt_iff.mp (π.regularProj p)).2.contDiffAt
      (Filter.mem_of_superset Filter.univ_mem (fun w _ => ⟨w, rfl⟩))
  have hd : fderiv ℝ (projectionChart π p) (chartAt T p p) =
      tangentD ℝ T B π.proj p :=
    preferred_derivative ((π.regularProj p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hbr := bracket_on_coordinates hp hX hY huπ hvπ
  rw [hd] at hbr
  have hA (v : T) : DifferentiableAt ℝ
      (fun z : T × T => connectionChart A p z.1 z.2) (chartAt T p p, v) :=
    (A.smoothForm p v).differentiableAt (by simp)
  have hcurv := exterior_of_zero (a := connectionChart A p) hA hX hY huA hvA
  rw [field_center p U, field_center p V, connection_center A p] at hcurv
  have hD (v : T) : tangentD ℝ T B π.proj p (induced A p v) =
      I • tangentD ℝ T B π.proj p v := (intertwines A p v).1
  have hL (v : T) : A.form p (induced A p v) = I • A.form p v :=
    (intertwines A p v).2
  constructor
  · exact vertical_of_zero (J := induced A p) (D := tangentD ℝ T B π.proj p) hD hbr
  · have hu := hU.2.self_of_nhds
    have hv := hV.2.self_of_nhds
    have hu0 := kills01 (D := A.form p) (J := induced A p) hL hu
    have hv0 := kills01 (D := A.form p) (J := induced A p) hL hv
    simp only [curvature02, part01_fixed hu, part01_fixed hv, connectionCurvature,
      hu0, hv0, sub_self, smul_zero, add_zero,
      eval_part10 (D := A.form p) (J := induced A p) hL]
    exact hcurv

end PrincipalBundle

end NzLean.NonlinearHarmonicMetrics.VerticalBracketCurvatureSign

end