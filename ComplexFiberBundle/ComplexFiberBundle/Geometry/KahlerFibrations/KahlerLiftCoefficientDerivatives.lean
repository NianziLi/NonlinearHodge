import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerLiftAt
import ComplexFiberBundle.Geometry.ComplexBundles.FiberDerivativeTransitionLaw
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section

open Complex Filter
open scoped Manifold ContDiff Topology ComplexConjugate
open NonlinearHodge.PaperGeometry.KahlerParallel (IsKahlerLiftAt)
open NzLean.ComplexGeometry.FiberDerivativeTransitionLaw (Vec axis)

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.RelativelyKahlerFibrations.KahlerLiftCoefficientDerivatives

/- Li–Sheng, arXiv:2602.13838v3, §4, Fiberwise Kähler metrics,
   proof of Proposition 4.14, line 1610.

   In an arbitrary local unitary trivialization the bundle projection
   is the first projection on U × Y and the vertical form is the fixed
   model form. The lifting condition fixes the base components of the
   two quotient lifts. Their vertical components are respectively the
   complex-linear A and conjugate-linear B below. We use the project's
   IsKahlerLiftAt equations in every fiber chart. The result is the real
   differentiation step in the proof of the proposition. -/

abbrev FiberField (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace V Y] :=
  ∀ y : Y, TangentSpace 𝓘(ℂ,V) y

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

/-- The middle equation is vanishing of the barred fiber differential.
The last equation is the Lie derivative of the fixed real form on two
fixed coordinate vectors. The complex coordinate of X + bar X is X. -/
def IsAutAt (g : V → V →L[ℝ] V →L[ℝ] ℝ) (z : V) (X : V → V) : Prop :=
  ContDiffAt ℝ ∞ X z ∧
  (∀ u : V, fderiv ℝ X z (I • u) = I • fderiv ℝ X z u) ∧
  (∀ u v : V, fderiv ℝ g z (X z) u v +
    g z (fderiv ℝ X z u) v + g z u (fderiv ℝ X z v) = 0)

omit [IsScalarTower ℝ ℂ V] in
private theorem autAt_congr {g : V → V →L[ℝ] V →L[ℝ] ℝ} {z : V}
    {X Z : V → V} (e : X =ᶠ[𝓝 z] Z) (h : IsAutAt g z Z) :
    IsAutAt g z X := by
  have de : fderiv ℝ X z = fderiv ℝ Z z := e.fderiv_eq
  refine ⟨h.1.congr_of_eventuallyEq e, ?_, ?_⟩
  · intro u
    rw [de]
    exact h.2.1 u
  · intro u v
    rw [de, e.eq_of_nhds]
    exact h.2.2 u v

private theorem differentiate_identity {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : E} {f g : E → W} {L M : E →L[ℝ] W}
    (hf : HasFDerivAt f L s) (hg : HasFDerivAt g M s)
    (he : f =ᶠ[𝓝 s] g) (d : E) : L d = M d := by
  have e : fderiv ℝ f s = fderiv ℝ g s := he.fderiv_eq
  rw [hf.fderiv, hg.fderiv] at e
  exact DFunLike.congr_fun e d

/-- In the unitary frame the base component of the derivative of the
fiber form vanishes. Restriction of the complex fiber differential to
real scalars gives the Cauchy–Riemann equation. -/
private theorem fixed_equations
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {s : E} {z : V}
    {K : E → E × V → V} (hg : DifferentiableAt ℝ g z)
    (hk : IsKahlerLiftAt (fun p : E × V => g p.2) (s,z) K) (b : E) :
    (∀ u : V, fderiv ℝ (K b) (s,z) (0,I • u) =
      I • fderiv ℝ (K b) (s,z) (0,u)) ∧
    (∀ u v : V, fderiv ℝ g z (K b (s,z)) u v +
      g z (fderiv ℝ (K b) (s,z) (0,u)) v +
      g z u (fderiv ℝ (K b) (s,z) (0,v)) = 0) := by
  have h := hk b
  constructor
  · intro u
    have hr := (h.1.differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s z)
    have hc : DifferentiableAt ℂ (fun w : V => K b (s,w)) z := h.2.1
    have eq := hr.unique (hc.hasFDerivAt.restrictScalars ℝ)
    have r (w : V) : fderiv ℝ (K b) (s,z) (0,w) =
        fderiv ℂ (fun a => K b (s,a)) z w :=
      DFunLike.congr_fun eq w
    rw [r (I • u), r u, map_smul]
  · intro u v
    have eg : fderiv ℝ (fun p : E × V => g p.2) (s,z) (b,K b (s,z)) =
        fderiv ℝ g z (K b (s,z)) :=
      DFunLike.congr_fun
        (hg.hasFDerivAt.comp (s,z) (ContinuousLinearMap.snd ℝ E V).hasFDerivAt).fderiv
        (b,K b (s,z))
    rw [← eg]
    exact h.2.2 u v

/-- Differentiate the holomorphicity and Lie derivative equations at
fixed z. Symmetry of the second real differential interchanges the
base derivative and the fiber derivative. -/
private theorem fixed_chart_derivatives
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {s : E} {z : V}
    {K : E → E × V → V} (hg : DifferentiableAt ℝ g z)
    (hk : ∀ᶠ t in 𝓝 s,
      IsKahlerLiftAt (fun p : E × V => g p.2) (t,z) K) (b d : E) :
    IsAutAt g z (fun w => K b (s,w)) ∧
    IsAutAt g z (fun w => fderiv ℝ (K b) (s,w) (d,0)) := by
  have h0 := hk.self_of_nhds
  have hf : ContDiffAt ℝ ∞ (K b) (s,z) := (h0 b).1
  have df := (hf.differentiableAt (by simp)).hasFDerivAt
  have fiber := hasFDerivAt_prodMk_right (𝕜 := ℝ) s z
  have base := hasFDerivAt_prodMk_left (𝕜 := ℝ) s z
  have emb : ContDiffAt ℝ ∞ (fun w : V => (s,w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  constructor
  · have eqs := fixed_equations hg h0 b
    have r (u : V) : fderiv ℝ (fun w => K b (s,w)) z u =
        fderiv ℝ (K b) (s,z) (0,u) :=
      DFunLike.congr_fun (df.comp z fiber).fderiv u
    refine ⟨hf.comp z emb, ?_, ?_⟩
    · intro u
      rw [r (I • u), r u]
      exact eqs.1 u
    · intro u v
      rw [r u, r v]
      exact eqs.2 u v
  · have hf2 : ContDiffAt ℝ ∞ (fderiv ℝ (K b)) (s,z) :=
      hf.fderiv_right (by simp)
    let ev (a : E × V) : ((E × V) →L[ℝ] V) →L[ℝ] V :=
      (ContinuousLinearMap.id ℝ ((E × V) →L[ℝ] V)).flip a
    have evalD (a : E × V) :
        HasFDerivAt (fun p => fderiv ℝ (K b) p a)
          ((ev a).comp (fderiv ℝ (fderiv ℝ (K b)) (s,z))) (s,z) :=
      (ev a).hasFDerivAt.comp (s,z)
        (hf2.differentiableAt (by simp)).hasFDerivAt
    have smooth : ContDiffAt ℝ ∞
        (fun p => fderiv ℝ (K b) p (d,0)) (s,z) :=
      hf2.clm_apply contDiffAt_const
    have mixed (u : V) :
        fderiv ℝ (fun w => fderiv ℝ (K b) (s,w) (d,0)) z u =
          fderiv ℝ (fderiv ℝ (K b)) (s,z) (d,0) (0,u) := by
      calc
        _ = fderiv ℝ (fderiv ℝ (K b)) (s,z) (0,u) (d,0) :=
          DFunLike.congr_fun ((evalD (d,0)).comp z fiber).fderiv u
        _ = _ := hf.isSymmSndFDerivAt (by simp) (0,u) (d,0)
    have fiberD (u : V) := (evalD (0,u)).comp s base
    refine ⟨smooth.comp z emb, ?_, ?_⟩
    · intro u
      rw [mixed (I • u), mixed u]
      let J : V →L[ℝ] V := (I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
      have eq : (fun t => fderiv ℝ (K b) (t,z) (0,I • u)) =ᶠ[𝓝 s]
          (fun t => I • fderiv ℝ (K b) (t,z) (0,u)) :=
        hk.mono fun t ht => (fixed_equations hg ht b).1 u
      exact differentiate_identity (fiberD (I • u))
        (J.hasFDerivAt.comp s (fiberD u)) eq d
    · intro u v
      rw [mixed u, mixed v]
      let P : V →L[ℝ] ℝ := ((fderiv ℝ g z).flip u).flip v
      let Q : V →L[ℝ] ℝ := (g z).flip v
      let R : V →L[ℝ] ℝ := g z u
      have eq : (fun t => P (K b (t,z)) +
          Q (fderiv ℝ (K b) (t,z) (0,u)) +
          R (fderiv ℝ (K b) (t,z) (0,v))) =ᶠ[𝓝 s]
          (fun _ => (0 : ℝ)) :=
        hk.mono fun t ht => (fixed_equations hg ht b).2 u v
      have dP := P.hasFDerivAt.comp s (df.comp s base)
      have dQ := Q.hasFDerivAt.comp s (fiberD u)
      have dR := R.hasFDerivAt.comp s (fiberD v)
      exact differentiate_identity ((dP.add dQ).add dR)
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) s) eq d

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]

/-- Components in the preferred chart defining the tangent space at y. -/
def atPoint (X : FiberField V Y) (y : Y) : V := X y

/-- The tangent transition from the preferred chart at y to the chart at c. -/
def frameMap (c y : Y) : V →L[ℝ] V :=
  fderiv ℝ (fun a : V => chartAt V c ((chartAt V y).symm a)) (chartAt V y y)

def chartField (c : Y) (X : FiberField V Y) (z : V) : V :=
  frameMap (V := V) c ((chartAt V c).symm z)
    (atPoint X ((chartAt V c).symm z))

def chartFamily (c : Y) (X : E → FiberField V Y) (p : E × V) : V :=
  chartField c (X p.1) p.2

/-- Real differentiation with the point of the model fiber held fixed. -/
def baseD (X : E → FiberField V Y) (s d : E) : FiberField V Y :=
  fun y => fderiv ℝ (fun t => atPoint (X t) y) s d

omit [IsScalarTower ℝ ℂ V] in
private theorem chartField_center (y : Y) (X : FiberField V Y) :
    chartField y X (chartAt V y y) = atPoint X y := by
  have hy : y ∈ (chartAt V y).source := mem_chart_source V y
  have e : (fun a : V => chartAt V y ((chartAt V y).symm a)) =ᶠ[𝓝 (chartAt V y y)]
      (fun a : V => a) := by
    filter_upwards [(chartAt V y).open_target.mem_nhds
      ((chartAt V y).map_source hy)] with a ha
    exact (chartAt V y).right_inv ha
  have hid : HasFDerivAt (fun a : V => a) (ContinuousLinearMap.id ℝ V)
      (chartAt V y y) := (ContinuousLinearMap.id ℝ V).hasFDerivAt
  have hd : frameMap (V := V) y y = ContinuousLinearMap.id ℝ V :=
    (hid.congr_of_eventuallyEq e).fderiv
  unfold chartField
  rw [(chartAt V y).left_inv hy]
  exact DFunLike.congr_fun hd (atPoint X y)

omit [IsScalarTower ℝ ℂ V] in
/-- The fiber chart transition is fixed during base differentiation. -/
private theorem chartField_baseD (X : E → FiberField V Y) (s d : E)
    (hx : ∀ c : Y, ∀ z ∈ (chartAt V c).target,
      DifferentiableAt ℝ (chartFamily c X) (s,z))
    (c : Y) (z : V) (hz : z ∈ (chartAt V c).target) :
    chartField c (baseD X s d) z =
      fderiv ℝ (chartFamily c X) (s,z) (d,0) := by
  let y := (chartAt V c).symm z
  have hy : chartAt V y y ∈ (chartAt V y).target :=
    (chartAt V y).map_source (mem_chart_source V y)
  have hcomp := (hx y (chartAt V y y) hy).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) s (chartAt V y y))
  have hc := hcomp.differentiableAt
  change DifferentiableAt ℝ
    (fun t : E => chartField y (X t) (chartAt V y y)) s at hc
  have hv : DifferentiableAt ℝ (fun t => atPoint (X t) y) s := by
    simpa only [chartField_center] using hc
  have df := (frameMap (V := V) c y).hasFDerivAt.comp s hv.hasFDerivAt
  have dg := (hx c z hz).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) s z)
  exact DFunLike.congr_fun (df.unique dg) d

/-- The real tensor ω_Y is given in the preferred tangent frames at the
points of Y. Pull both arguments back along the inverse fiber chart. -/
def chartForm (omegaY : Y → V →L[ℝ] V →L[ℝ] ℝ) (c : Y) (z : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let y := (chartAt V c).symm z
  let T := fderiv ℝ (fun a : V => chartAt V y ((chartAt V c).symm a)) z
  (((omegaY y).comp T).flip.comp T).flip

/-- Smoothness, alternation, type (1,1), positivity and closedness of
ω_Y in the fixed holomorphic atlas of the model fiber. -/
def IsModelKahler (omegaY : Y → V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ c : Y, ∀ z ∈ (chartAt V c).target,
    let g := chartForm omegaY c
    ContDiffAt ℝ ∞ g z ∧
    (∀ u v : V, g z u v = -g z v u) ∧
    (∀ u v : V, g z (I • u) (I • v) = g z u v) ∧
    (∀ u : V, u ≠ 0 → 0 < g z u (I • u)) ∧
    (∀ u v w : V, fderiv ℝ g z u v w +
      fderiv ℝ g z v w u + fderiv ℝ g z w u v = 0)

/-- Membership of a section of TY in aut(Y,ω_Y), tested throughout
all fiber charts by the holomorphicity and preservation equations. -/
def IsAut (omegaY : Y → V →L[ℝ] V →L[ℝ] ℝ) (X : FiberField V Y) : Prop :=
  ∀ c : Y, ∀ z ∈ (chartAt V c).target,
    IsAutAt (chartForm omegaY c) z (chartField c X)

private theorem lift_fields {U : Set E} (hU : IsOpen U)
    {omegaY : Y → V →L[ℝ] V →L[ℝ] ℝ} (hModel : IsModelKahler omegaY)
    (F : E → E → FiberField V Y)
    (hK : ∀ s ∈ U, ∀ c : Y, ∀ z ∈ (chartAt V c).target,
      IsKahlerLiftAt (fun p : E × V => chartForm omegaY c p.2) (s,z)
        (fun b => chartFamily c (F b)))
    {s : E} (hs : s ∈ U) (b d : E) :
    IsAut omegaY (F b s) ∧ IsAut omegaY (baseD (F b) s d) := by
  have hx (c : Y) (z : V) (hz : z ∈ (chartAt V c).target) :
      DifferentiableAt ℝ (chartFamily c (F b)) (s,z) :=
    (hK s hs c z hz b).1.differentiableAt (by simp)
  have both (c : Y) (z : V) (hz : z ∈ (chartAt V c).target) :
      IsAutAt (chartForm omegaY c) z (chartField c (F b s)) ∧
      IsAutAt (chartForm omegaY c) z
        (fun w => fderiv ℝ (chartFamily c (F b)) (s,w) (d,0)) := by
    have near : ∀ᶠ t in 𝓝 s,
        IsKahlerLiftAt (fun p : E × V => chartForm omegaY c p.2) (t,z)
          (fun a => chartFamily c (F a)) := by
      filter_upwards [hU.mem_nhds hs] with t ht
      exact hK t ht c z hz
    have hg : DifferentiableAt ℝ (chartForm omegaY c) z :=
      (hModel c z hz).1.differentiableAt (by simp)
    have result := fixed_chart_derivatives
      (K := fun a => chartFamily c (F a)) hg near b d
    exact result
  constructor
  · intro c z hz
    exact (both c z hz).1
  · intro c z hz
    refine autAt_congr ?_ (both c z hz).2
    filter_upwards [(chartAt V c).open_target.mem_nhds hz] with w hw
    exact chartField_baseD (F b) s d hx c w hw

variable {m : ℕ}
  (A : Vec m → ∀ y : Y, Vec m →ₗ[ℂ] TangentSpace 𝓘(ℂ,V) y)
  (B : Vec m → ∀ y : Y, Vec m →ₛₗ[starRingEnd ℂ] TangentSpace 𝓘(ℂ,V) y)

/-- In the unitary product frame the chosen connection supplies A and
the prescribed Dolbeault lift supplies B. The base projection of the
real horizontal lift is b. Its vertical (1,0) component is A(b)+B(b).
Values outside the open base chart may be extended arbitrarily. -/
def productLift (s : Vec m) (y : Y) (b : Vec m) :
    Vec m × TangentSpace 𝓘(ℂ,V) y :=
  (b, A s y b + B s y b)

def vertical (b s : Vec m) : FiberField V Y :=
  fun y => (productLift A B s y b).2

def vField (e s : Vec m) : FiberField V Y :=
  fun y => (2 : ℂ)⁻¹ • (A s y e + B s y e)

def wField (e s : Vec m) : FiberField V Y :=
  fun y => ((2 : ℂ) * I)⁻¹ • (B s y e - A s y e)

private theorem conjugation_fixes_two : starRingEnd ℂ (2 : ℂ) = 2 := by
  rw [← one_add_one_eq_two, map_add, map_one]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Half of the real x-direction lift gives v. -/
private theorem v_vertical (e : Vec m) :
    vField A B e = vertical A B ((2 : ℂ)⁻¹ • e) := by
  funext s y
  change (2 : ℂ)⁻¹ • (A s y e + B s y e) =
    A s y ((2 : ℂ)⁻¹ • e) + B s y ((2 : ℂ)⁻¹ • e)
  have r : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, conjugation_fixes_two]
  rw [map_smul, map_smulₛₗ, r, smul_add]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- The scalar -(2I)⁻¹ is I/2. Conjugate linearity of B gives the
opposite sign on the barred coefficient of the y-direction lift. -/
private theorem w_vertical (e : Vec m) :
    wField A B e = vertical A B ((-((2 : ℂ) * I)⁻¹) • e) := by
  have r : starRingEnd ℂ (-((2 : ℂ) * I)⁻¹) = ((2 : ℂ) * I)⁻¹ := by
    rw [map_neg, map_inv₀, map_mul, conjugation_fixes_two,
      Complex.conj_I, mul_neg, inv_neg, neg_neg]
  funext s y
  change ((2 : ℂ) * I)⁻¹ • (B s y e - A s y e) =
    A s y ((-((2 : ℂ) * I)⁻¹) • e) + B s y ((-((2 : ℂ) * I)⁻¹) • e)
  rw [map_smul, map_smulₛₗ, r, neg_smul, smul_sub, sub_eq_add_neg, add_comm]

/-- Proposition 4.14, real coefficient differentiation step. In each
unitary trivialization, for every pair of coordinate indices and either
real coordinate direction, v_i, w_i and both real derivatives are
holomorphic infinitesimal symmetries of the fixed model Kähler form.
The two real coordinate vectors are e_k and I times e_k. -/
theorem realCoefficientDerivatives
    [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) ∞ Y]
    {U : Set (Vec m)} (hU : IsOpen U)
    (omegaY : Y → V →L[ℝ] V →L[ℝ] ℝ) (hModel : IsModelKahler omegaY)
    (hK : ∀ s ∈ U, ∀ c : Y, ∀ z ∈ (chartAt V c).target,
      IsKahlerLiftAt (fun p : Vec m × V => chartForm omegaY c p.2) (s,z)
        (fun b => chartFamily c (vertical A B b)))
    (i k : Fin m) (s : Vec m) (hs : s ∈ U) :
    ∀ d ∈ ({axis k, I • axis k} : Set (Vec m)),
      IsAut omegaY (vField A B (axis i) s) ∧
      IsAut omegaY (wField A B (axis i) s) ∧
      IsAut omegaY (baseD (vField A B (axis i)) s d) ∧
      IsAut omegaY (baseD (wField A B (axis i)) s d) := by
  intro d _
  have hv := lift_fields hU hModel (vertical A B) hK hs ((2 : ℂ)⁻¹ • axis i) d
  have hw := lift_fields hU hModel (vertical A B) hK hs
    ((-((2 : ℂ) * I)⁻¹) • axis i) d
  rw [v_vertical A B (axis i), w_vertical A B (axis i)]
  exact ⟨hv.1, hw.1, hv.2, hw.2⟩

end NzLean.RelativelyKahlerFibrations.KahlerLiftCoefficientDerivatives

end
