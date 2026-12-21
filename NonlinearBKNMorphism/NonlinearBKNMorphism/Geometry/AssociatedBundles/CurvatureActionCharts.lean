import NonlinearBKNMorphism.Geometry.AssociatedBundles.RelativeHolomorphicityOfAssociatedLifts
import NonlinearBKNMorphism.Algebra.LieTheory.InfinitesimalAction
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.DifferentialGeometry.Lemma232

universe u

/- Li–Sheng, arXiv:2602.13838v3, §2, Associated bundles,
Lemma 2.32 (lem:curvature_correspondence).

We calculate in all local gauges of the principal bundle of Lemma 2.30.
The gauge potential is the pullback of the given principal connection
form. The two Boolean indices true and false denote holomorphic and
antiholomorphic arguments, respectively. Tensor identities are expressed
by equality of their coefficients in all gauges and fiber charts.

The subsequent parent application is thm:atiyah_associated. Its comparison
with the Dolbeault representative of the Atiyah class remains separate,
as do the moduli and comparison constructions of Theorem 1.16 = 6.32. -/

section DifferentialCalculus

/-- The chain rule with the evaluation point specified independently.
This allows the inner map to be inferred from its differential before
identifying its value with the point of the outer differential. -/
theorem compAtImage {U E W : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → E} {g : E → W} {x : U} {y : E} {T : U →L[ℝ] E}
    (hg : DifferentiableAt ℝ g y) (hf : HasFDerivAt f T x)
    (he : f x = y) :
    HasFDerivAt (g ∘ f) ((fderiv ℝ g y).comp T) x := by
  subst y
  exact hg.hasFDerivAt.comp x hf

variable {B L V : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L]
  [IsScalarTower ℝ ℂ L]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

def splitC (p : Bool) (a b : V) : V :=
  if p then coeff10 a b else coeff01 a b

omit [NormedSpace ℝ L] [IsScalarTower ℝ ℂ L] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem splitC_map (T : L →ₗ[ℂ] V) (p : Bool) (a b : L) :
    splitC p (T a) (T b) = T (splitC p a b) := by
  cases p <;> simp [splitC, coeff10, coeff01, map_smul]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem splitC_add (p : Bool) (a b c d : V) :
    splitC p (a + b) (c + d) = splitC p a c + splitC p b d := by
  cases p <;> simp [splitC, coeff10, coeff01, smul_add, smul_sub] <;> abel

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
theorem splitC_anti (T : B →L[ℝ] V)
    (hI : ∀ w, T (Complex.I • w) = -(Complex.I • T w))
    (p : Bool) (a b : B) :
    splitC p (T a) (T b) = T (splitC (!p) a b) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have half (w : B) : T ((2 : ℂ)⁻¹ • w) = (2 : ℂ)⁻¹ • T w := by
    have e : (2 : ℂ) • T ((2 : ℂ)⁻¹ • w) = T w := by
      rw [two_smul, ← map_add, ← two_smul ℂ, smul_inv_smul₀ h2]
    calc
      T ((2 : ℂ)⁻¹ • w) =
          (2 : ℂ)⁻¹ • ((2 : ℂ) • T ((2 : ℂ)⁻¹ • w)) :=
        (inv_smul_smul₀ h2 _).symm
      _ = _ := by rw [e]
  cases p <;> simp [splitC, coeff10, coeff01, half, hI, sub_eq_add_neg]

/-- Wirtinger differentiation of a coefficient in a fixed chart. -/
def delta (p : Bool) (f : B → V) (x v : B) : V :=
  splitC p (fderiv ℝ f x v) (fderiv ℝ f x (Complex.I • v))

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
theorem delta_const (p : Bool) (c : V) (x v : B) :
    delta p (fun _ : B => c) x v = 0 := by
  have d : HasFDerivAt (fun _ : B => c) (0 : B →L[ℝ] V) x :=
    hasFDerivAt_const c x
  unfold delta
  rw [d.fderiv]
  simp [splitC, coeff10, coeff01]

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
theorem delta_zero (p : Bool) (f : B → V) (x : B) :
    delta p f x 0 = 0 := by
  simp [delta, splitC, coeff10, coeff01]

omit [IsScalarTower ℝ ℂ B] in
theorem delta_map [FiniteDimensional ℂ L] (T : L →ₗ[ℂ] V)
    {f : B → L} {x : B} (h : DifferentiableAt ℝ f x)
    (p : Bool) (v : B) :
    delta p (fun t => T (f t)) x v = T (delta p f x v) := by
  let C : L →L[ℂ] V := ⟨T, T.continuous_of_finiteDimensional⟩
  have d : HasFDerivAt (fun t => T (f t))
      ((C.restrictScalars ℝ).comp (fderiv ℝ f x)) x :=
    (C.restrictScalars ℝ).hasFDerivAt.comp x h.hasFDerivAt
  unfold delta
  rw [d.fderiv]
  exact splitC_map T p (fderiv ℝ f x v) (fderiv ℝ f x (Complex.I • v))

theorem delta_holomorphic {f : V → V} {x : V}
    (h : DifferentiableAt ℂ f x) (v : V) :
    delta true f x v = fderiv ℂ f x v ∧ delta false f x v = 0 := by
  have d := h.hasFDerivAt.restrictScalars ℝ
  unfold delta
  rw [d.fderiv]
  change coeff10 (fderiv ℂ f x v) (fderiv ℂ f x (Complex.I • v)) =
      fderiv ℂ f x v ∧
    coeff01 (fderiv ℂ f x v) (fderiv ℂ f x (Complex.I • v)) = 0
  rw [map_smul]
  constructor
  · unfold coeff10
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
      ← two_smul ℂ, inv_smul_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)]
  · unfold coeff01
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

/-- The chain rule with a varying vector in a family of linear maps. -/
theorem derivative_vary {R : L → B →L[ℝ] V} {b : L → B} {x : L}
    (hR : DifferentiableAt ℝ (fun p : L × B => R p.1 p.2) (x,b x))
    (hb : DifferentiableAt ℝ b x) (v : L) :
    fderiv ℝ (fun t => R t (b t)) x v =
      fderiv ℝ (fun t => R t (b x)) x v + R x (fderiv ℝ b x v) := by
  let D := fderiv ℝ (fun p : L × B => R p.1 p.2) (x,b x)
  have d₁ : HasFDerivAt (fun t => R t (b t))
      (D.comp ((ContinuousLinearMap.id ℝ L).prod (fderiv ℝ b x))) x := by
    have h := compAtImage hR
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hb.hasFDerivAt) rfl
    exact h
  have d₂ : HasFDerivAt (fun t => R t (b x))
      (D.comp ((ContinuousLinearMap.id ℝ L).prod (0 : L →L[ℝ] B))) x := by
    have h := compAtImage hR
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (b x) x)) rfl
    exact h
  have d₃ : HasFDerivAt (fun w => R x w)
      (D.comp ((0 : B →L[ℝ] L).prod (ContinuousLinearMap.id ℝ B))) (b x) := by
    have h := compAtImage hR
      ((hasFDerivAt_const x (b x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (b x))) rfl
    exact h
  have dr : HasFDerivAt (fun w => R x w) (R x) (b x) := (R x).hasFDerivAt
  have e : R x (fderiv ℝ b x v) = D (0,fderiv ℝ b x v) :=
    DFunLike.congr_fun (dr.fderiv.symm.trans d₃.fderiv) (fderiv ℝ b x v)
  rw [d₁.fderiv, d₂.fderiv]
  change D (v,fderiv ℝ b x v) = D (v,0) + R x (fderiv ℝ b x v)
  rw [e, ← map_add]
  simp

theorem delta_vary {R : L → B →L[ℝ] V} {b : L → B} {x : L}
    (hR : DifferentiableAt ℝ (fun p : L × B => R p.1 p.2) (x,b x))
    (hb : DifferentiableAt ℝ b x)
    (hI : ∀ w, R x (Complex.I • w) = -(Complex.I • R x w))
    (p : Bool) (v : L) :
    delta p (fun t => R t (b t)) x v =
      delta p (fun t => R t (b x)) x v + R x (delta (!p) b x v) := by
  unfold delta
  rw [derivative_vary hR hb v, derivative_vary hR hb (Complex.I • v),
    splitC_add, splitC_anti (R x) hI]

/-- The ordinary bracket of holomorphic vector fields. -/
def fieldBracket (X Y : V → V) (z : V) : V :=
  fderiv ℂ Y z (X z) - fderiv ℂ X z (Y z)

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem fieldBracket_congr {X X' Y Y' : V → V} {z : V}
    (hX : X =ᶠ[𝓝 z] X') (hY : Y =ᶠ[𝓝 z] Y') :
    fieldBracket X Y z = fieldBracket X' Y' z := by
  unfold fieldBracket
  rw [hX.fderiv_eq, hY.fderiv_eq, hX.eq_of_nhds, hY.eq_of_nhds]

/-- The Lie algebra bracket computed using negative right-invariant
fields. The outer minus sign gives the left-invariant convention. -/
def algebraBracket (m : L × L → L) (a b : L) : L :=
  -fieldBracket (fun g => tau m g a) (fun g => tau m g b) 0

omit [NormedSpace ℝ L] [IsScalarTower ℝ ℂ L] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem negative_slice (F : L × V → V) (z : V) (a : L)
    (h : DifferentiableAt ℂ F (0,z)) :
    fderiv ℂ (fun w : L => F (w,z)) 0 (-a) = tau F z a := by
  have i : HasFDerivAt (fun w : L => (w,z))
      ((ContinuousLinearMap.id ℂ L).prod (0 : L →L[ℂ] V)) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) (0 : L)).prodMk (hasFDerivAt_const z 0)
  have d : HasFDerivAt (fun w : L => F (w,z)) _ 0 :=
    h.hasFDerivAt.comp 0 i
  rw [d.fderiv]
  exact horizontalSign F z a

/-- Differentiate the orbit map and apply naturality of the Lie
bracket to the related signed infinitesimal fields. -/
theorem signed_action_bracket [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]
    (m : L × L → L) (F : L × V → V) (z : V)
    (hm : ContDiffAt ℂ 2 m (0,0)) (hf : ContDiffAt ℂ 2 F (0,z))
    (unit : F (0,z) = z)
    (leftId : (fun g => m (0,g)) =ᶠ[𝓝 0] id)
    (assoc : ∀ᶠ g in 𝓝 (0 : L),
      (fun h => F (m (h,g),z)) =ᶠ[𝓝 (0 : L)] (fun h => F (h,F (g,z))))
    (a b : L) :
    fieldBracket (fun w => tau F w a) (fun w => tau F w b) z =
      tau F z (algebraBracket m a b) := by
  let q : L → V := fun g => F (g,z)
  have di : ContDiffAt ℂ 2 (fun g : L => (g,z)) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have dq : ContDiffAt ℂ 2 q 0 := hf.comp 0 di
  have hm₀ : ∀ᶠ p in 𝓝 ((0 : L),(0 : L)), ContDiffAt ℂ 2 m p :=
    hm.eventually (by simp)
  have hf₀ : ∀ᶠ p in 𝓝 ((0 : L),z), ContDiffAt ℂ 2 F p :=
    hf.eventually (by simp)
  have hn₁ : ∀ᶠ g : L in 𝓝 0, DifferentiableAt ℂ m (0,g) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hm₀).mono
      fun _ h => h.differentiableAt (by norm_num)
  have hn₂ : ∀ᶠ g : L in 𝓝 0, DifferentiableAt ℂ q g :=
    (dq.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have hn₃ : ∀ᶠ g : L in 𝓝 0, DifferentiableAt ℂ F (0,q g) := by
    have dc : ContinuousAt (fun g : L => ((0 : L),q g)) 0 :=
      continuous_const.continuousAt.prodMk dq.continuousAt
    have e : (fun g : L => ((0 : L),q g)) 0 = (0,z) := Prod.ext rfl unit
    exact (dc.eventually (e.symm ▸ hf₀)).mono
      fun _ h => h.differentiableAt (by norm_num)
  have related (w : L) : (fun g => fderiv ℂ q g (tau m g w)) =ᶠ[𝓝 0]
      (fun t => tau F t w) ∘ q := by
    filter_upwards [hn₁, hn₂, hn₃, leftId, assoc] with g dm da db hg he
    change m (0,g) = g at hg
    have hc : DifferentiableAt ℂ (fun h : L => m (h,g)) 0 :=
      dm.comp 0 (differentiableAt_id.prodMk (differentiableAt_const g))
    have hq : DifferentiableAt ℂ q (m (0,g)) := by
      rw [hg]
      exact da
    have he' : (q ∘ (fun h : L => m (h,g))) =ᶠ[𝓝 (0 : L)]
        (fun h => F (h,q g)) := he
    have ce := fderiv_comp (0 : L) hq hc
    have hh := congrArg (fun T : L →L[ℂ] V => T (-w))
      (he'.fderiv_eq.symm.trans ce)
    change fderiv ℂ (fun h => F (h,q g)) 0 (-w) =
      fderiv ℂ q (m (0,g)) (fderiv ℂ (fun h : L => m (h,g)) 0 (-w)) at hh
    rw [negative_slice F (q g) w db, hg, negative_slice m g w dm] at hh
    exact hh.symm
  have dr (w : L) : DifferentiableAt ℂ (fun g => tau m g w) 0 :=
    tauRegular m w 0 (hm₀.mono fun _ h => h.differentiableAt (by norm_num))
  have df (w : L) : DifferentiableAt ℂ (fun t => tau F t w) (q 0) := by
    rw [show q 0 = z from unit]
    exact tauRegular F w z (hf₀.mono fun _ h => h.differentiableAt (by norm_num))
  have h := (SemisimpleEnergy.lieBracket_related 0 dq
    (dr a) (dr b) (df a) (df b) (related a) (related b)).symm
  rw [show q 0 = z from unit] at h
  change fieldBracket (fun w => tau F w a) (fun w => tau F w b) z =
    fderiv ℂ q 0 (fieldBracket (fun g => tau m g a) (fun g => tau m g b) 0) at h
  have e := negative_slice F z (algebraBracket m a b)
    (hf.differentiableAt (by norm_num))
  unfold algebraBracket at e
  rw [neg_neg] at e
  exact h.trans e

end DifferentialCalculus

section Charts

/-- Translated manifold coordinates, allowing the identity chart to
have its origin at the group identity. -/
structure Patch (M : ComplexManifold.{u}) where
  center : M.carrier
  shift : M.model

namespace Patch

variable {M : ComplexManifold.{u}} (i : Patch M)

def src : Set M.carrier := (chartAt M.model i.center).source

def window : Set M.model :=
  {x | x + i.shift ∈ (chartAt M.model i.center).target}

def read (x : M.carrier) : M.model := chartAt M.model i.center x - i.shift

def back (x : M.model) : M.carrier :=
  (chartAt M.model i.center).symm (x + i.shift)

theorem window_open : IsOpen i.window :=
  (chartAt M.model i.center).open_target.preimage
    (show Continuous (fun x : M.model => x + i.shift) from
      continuous_id.add continuous_const)

theorem back_mem {x : M.model} (hx : x ∈ i.window) : i.back x ∈ i.src := by
  change x + i.shift ∈ (chartAt M.model i.center).target at hx
  exact (chartAt M.model i.center).map_target hx

theorem back_read {x : M.carrier} (hx : x ∈ i.src) :
    i.back (i.read x) = x := by
  unfold back read
  rw [sub_add_cancel, (chartAt M.model i.center).left_inv hx]

theorem read_back {x : M.model} (hx : x ∈ i.window) :
    i.read (i.back x) = x := by
  change x + i.shift ∈ (chartAt M.model i.center).target at hx
  unfold read back
  rw [(chartAt M.model i.center).right_inv hx, add_sub_cancel_right]

theorem back_cont {x : M.model} (hx : x ∈ i.window) :
    ContinuousAt i.back x := by
  let e := chartAt M.model i.center
  have h : x + i.shift ∈ e.symm.source := hx
  have d : ContinuousAt (fun t : M.model => t + i.shift) x :=
    continuousAt_id.add continuousAt_const
  exact ContinuousAt.comp (f := fun t : M.model => t + i.shift)
    (e.symm.continuousAt h) d

end Patch

def identityPatch (G : ComplexManifold.{u}) [Group G.carrier] : Patch G :=
  ⟨1, chartAt G.model (1 : G.carrier) 1⟩

theorem identity_mem (G : ComplexManifold.{u}) [Group G.carrier] :
    (0 : G.model) ∈ (identityPatch G).window := by
  let e := chartAt G.model (1 : G.carrier)
  change (0 : G.model) + e 1 ∈ e.target
  rw [zero_add]
  exact e.map_source (mem_chart_source G.model (1 : G.carrier))

theorem identity_back (G : ComplexManifold.{u}) [Group G.carrier] :
    (identityPatch G).back 0 = 1 := by
  let e := chartAt G.model (1 : G.carrier)
  change e.symm (0 + e 1) = 1
  rw [zero_add, e.left_inv (mem_chart_source G.model (1 : G.carrier))]

def chartExpression (M N K : ComplexManifold.{u})
    (F : M.carrier → N.carrier → K.carrier)
    (i : Patch M) (j : Patch N) (k : Patch K) (p : M.model × N.model) : K.model :=
  k.read (F (i.back p.1) (j.back p.2))

/-- Joint holomorphicity in product charts, expressed by local complex
analyticity on the domains of the coordinate expressions. -/
def HolPair (M N K : ComplexManifold.{u})
    (F : M.carrier → N.carrier → K.carrier) : Prop :=
  Continuous (fun p : M.carrier × N.carrier => F p.1 p.2) ∧
  ∀ (i : Patch M) (j : Patch N) (k : Patch K) (a : M.model) (b : N.model),
    a ∈ i.window → b ∈ j.window → F (i.back a) (j.back b) ∈ k.src →
    ∃ U : Set (M.model × N.model), IsOpen U ∧ (a,b) ∈ U ∧
      AnalyticOnNhd ℂ (chartExpression M N K F i j k) U

theorem chart_regular {M N K : ComplexManifold.{u}}
    {F : M.carrier → N.carrier → K.carrier} (h : HolPair M N K F)
    (i : Patch M) (j : Patch N) (k : Patch K) (a : M.model) (b : N.model)
    (ha : a ∈ i.window) (hb : b ∈ j.window)
    (hk : F (i.back a) (j.back b) ∈ k.src) :
    ContDiffAt ℂ 2 (chartExpression M N K F i j k) (a,b) := by
  obtain ⟨U,ho,hm,hd⟩ := h.2 i j k a b ha hb hk
  have hr : ContDiffAt ℂ ⊤ (chartExpression M N K F i j k) (a,b) :=
    (hd.contDiffOn ho.uniqueDiffOn).contDiffAt (ho.mem_nhds hm)
  exact hr.of_le le_top

theorem stays_in_chart {M N K : ComplexManifold.{u}}
    {F : M.carrier → N.carrier → K.carrier} (h : HolPair M N K F)
    (i : Patch M) (j : Patch N) (k : Patch K) (a : M.model) (b : N.model)
    (ha : a ∈ i.window) (hk : F (i.back a) (j.back b) ∈ k.src) :
    ∀ᶠ w in 𝓝 a, F (i.back w) (j.back b) ∈ k.src := by
  have d : ContinuousAt (fun w => (i.back w,j.back b)) a :=
    (i.back_cont ha).prodMk continuousAt_const
  have dc : ContinuousAt (fun w => F (i.back w) (j.back b)) a :=
    h.1.continuousAt.comp d
  have hn : ∀ᶠ t in 𝓝 (F (i.back a) (j.back b)), t ∈ k.src :=
    (chartAt K.model k.center).open_source.mem_nhds hk
  exact dc.eventually hn

def LieGroupCharts (G : ComplexManifold.{u}) [Group G.carrier] : Prop :=
  HolPair G G G (fun g h => g * h) ∧
  MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (fun g : G.carrier => g⁻¹)

def ActionCharts (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] : Prop :=
  HolPair G Y Y (fun g y => g • y)

def multiplicationChart (G : ComplexManifold.{u}) [Group G.carrier] :
    G.model × G.model → G.model :=
  chartExpression G G G (fun g h => g * h)
    (identityPatch G) (identityPatch G) (identityPatch G)

def actionChart (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (j : Patch Y) : G.model × Y.model → Y.model :=
  chartExpression G Y Y (fun g y => g • y) (identityPatch G) j j

variable {G Y : ComplexManifold.{u}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] in
theorem action_regular (ha : ActionCharts G Y) (j : Patch Y) (z : Y.model)
    (hz : z ∈ j.window) : ContDiffAt ℂ 2 (actionChart G Y j) (0,z) := by
  have h : (identityPatch G).back 0 • j.back z ∈ j.src := by
    rw [identity_back, one_smul]
    exact j.back_mem hz
  exact chart_regular ha (identityPatch G) j j 0 z (identity_mem G) hz h

/-- The local action law follows from the group action after shrinking
both chart neighborhoods. -/
theorem chart_bracket (hg : LieGroupCharts G) (ha : ActionCharts G Y)
    (j : Patch Y) (z : Y.model) (hz : z ∈ j.window) (a b : G.model) :
    fieldBracket (fun w => tau (actionChart G Y j) w a)
      (fun w => tau (actionChart G Y j) w b) z =
      tau (actionChart G Y j) z (algebraBracket (multiplicationChart G) a b) := by
  let e := identityPatch G
  have he : (0 : G.model) ∈ e.window := identity_mem G
  have he₀ : e.back 0 = 1 := identity_back G
  have hm₀ : e.back 0 * e.back 0 ∈ e.src := by
    rw [he₀, one_mul]
    exact mem_chart_source G.model (1 : G.carrier)
  have hm : ContDiffAt ℂ 2 (multiplicationChart G) (0,0) :=
    chart_regular hg.1 e e e 0 0 he he hm₀
  have hy : e.back 0 • j.back z ∈ j.src := by
    rw [he₀, one_smul]
    exact j.back_mem hz
  refine signed_action_bracket (multiplicationChart G) (actionChart G Y j) z
    hm (action_regular ha j z hz) ?_ ?_ ?_ a b
  · change j.read (e.back 0 • j.back z) = z
    rw [he₀, one_smul, j.read_back hz]
  · filter_upwards [e.window_open.mem_nhds he] with g h
    change e.read (e.back 0 * e.back g) = g
    rw [he₀, one_mul, e.read_back h]
  · have hstay := stays_in_chart ha e j j 0 z he hy
    filter_upwards [hstay, e.window_open.mem_nhds he] with g hgy hgw
    have hmG : e.back 0 * e.back g ∈ e.src := by
      rw [he₀, one_mul]
      exact e.back_mem hgw
    filter_upwards [stays_in_chart hg.1 e e e 0 g he hmG] with h hh
    change j.read (e.back (e.read (e.back h * e.back g)) • j.back z) =
      j.read (e.back h • j.back (j.read (e.back g • j.back z)))
    rw [e.back_read hh, j.back_read hgy, mul_smul]

end Charts

end NzLean.DifferentialGeometry.Lemma232
end
