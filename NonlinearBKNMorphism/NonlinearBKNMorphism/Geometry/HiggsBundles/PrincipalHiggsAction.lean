import NonlinearBKNMorphism.Algebra.LieTheory.HolomorphicActionCharts
import NonlinearBKNMorphism.Geometry.AssociatedBundles.CurvatureCorrespondence
import Mathlib.Tactic.Abel

noncomputable section

open Filter
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.NonlinearHarmonicMetrics.Lemma54

universe u

/- Nonlinear Higgs bundles, §5, Lemma 5.4
(lem:pseudo_curvature_correspondence), source line 1851.

We use the smooth principal product charts of Lemma 2.30 and the
signed infinitesimal action and Wirtinger convention of Lemma 2.32.
Principal Dolbeault operators are presented by their invariant
antiholomorphic lifts. Adjoint Higgs fields are presented by invariant
vertical lifts. Their overlap laws involve only first differentials.
The symmetry of the second differential proves descent of the
alternating expressions. We compare the resulting forms on the actual
associated quotient fibers, without imposing a vanishing equation. -/

section Coordinates

open AssociatedHiggs

abbrev centered (M : ComplexManifold.{u}) (a b : M.carrier) : M.model :=
  encode M a b

abbrev fromCenter (M : ComplexManifold.{u}) (a : M.carrier) (z : M.model) :
    M.carrier := decode M a z

lemma centered_self (M : ComplexManifold.{u}) (a : M.carrier) :
    centered M a a = 0 := by
  change chartAt M.model a a - chartAt M.model a a = 0
  exact sub_self _

lemma fromCenter_zero (M : ComplexManifold.{u}) (a : M.carrier) :
    fromCenter M a 0 = a := by
  unfold fromCenter
  rw [decode_zero]

lemma fromCenter_centered (M : ComplexManifold.{u}) (a b : M.carrier)
    (hb : b ∈ (chartAt M.model a).source) :
    fromCenter M a (centered M a b) = b := by
  change (chartAt M.model a).symm
    (chartAt M.model a b - chartAt M.model a a + chartAt M.model a a) = b
  rw [sub_add_cancel]
  exact (chartAt M.model a).left_inv hb

lemma centered_fromCenter (M : ComplexManifold.{u}) (a : M.carrier) :
    ∀ᶠ z in 𝓝 (0 : M.model), centered M a (fromCenter M a z) = z := by
  let e := chartAt M.model a
  have hn : ∀ᶠ z in 𝓝 (0 : M.model), z ∈ centeredTarget M a :=
    (centeredTarget_open M a).mem_nhds (zero_mem_centeredTarget M a)
  filter_upwards [hn] with z hz
  have he : z + e a ∈ e.target := hz
  change e (e.symm (z + e a)) - e a = z
  rw [e.right_inv he]
  simp

lemma fromCenter_limit (M : ComplexManifold.{u}) (a : M.carrier) :
    Tendsto (fromCenter M a) (𝓝 0) (𝓝 a) := by
  have h := (decode_hol M (zero_mem_centeredTarget M a)).continuousAt.tendsto
  rw [decode_zero] at h
  exact h

abbrev actionAt (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (y : Y.carrier) :
    G.model × Y.model → Y.model := localAction G Y y

lemma actionAt_apply (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (y : Y.carrier) (w : G.model × Y.model) :
    actionAt G Y y w = centered Y y (fromCenter G 1 w.1 • fromCenter Y y w.2) := rfl

end Coordinates

lemma near_source {T : Type*} (M : ComplexManifold.{u}) (a : M.carrier)
    {l : Filter T} {f : T → M.carrier} (h : Tendsto f l (𝓝 a)) :
    ∀ᶠ t in l, f t ∈ (chartAt M.model a).source := by
  have hs : ∀ᶠ b in 𝓝 a, b ∈ (chartAt M.model a).source :=
    (chartAt M.model a).open_source.mem_nhds (mem_chart_source M.model a)
  exact h.eventually hs

def pairChart (M N R : ComplexManifold.{u})
    (F : M.carrier → N.carrier → R.carrier) (a : M.carrier) (b : N.carrier)
    (w : M.model × N.model) : R.model :=
  centered R (F a b) (F (fromCenter M a w.1) (fromCenter N b w.2))

/-- Holomorphic multiplication and holomorphic action are expressed in
centered chart neighborhoods, retaining the two complex derivatives
used in the infinitesimal action calculation. -/
def HolomorphicBinary (M N R : ComplexManifold.{u})
    (F : M.carrier → N.carrier → R.carrier) : Prop :=
  Continuous (fun w : M.carrier × N.carrier => F w.1 w.2) ∧
    ∀ a b, ∀ᶠ w in 𝓝 ((0 : M.model), (0 : N.model)),
      ContDiffAt ℂ 2 (pairChart M N R F a b) w

lemma pair_limit {M N R : ComplexManifold.{u}}
    {F : M.carrier → N.carrier → R.carrier} (h : HolomorphicBinary M N R F)
    {T : Type*} {l : Filter T} {p : T → M.carrier} {q : T → N.carrier}
    {a : M.carrier} {b : N.carrier}
    (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b)) :
    Tendsto (fun t => F (p t) (q t)) l (𝓝 (F a b)) :=
  (h.1.tendsto (a,b)).comp (hp.prodMk_nhds hq)

lemma first_slot {M N R : ComplexManifold.{u}}
    {F : M.carrier → N.carrier → R.carrier} (h : HolomorphicBinary M N R F)
    (a : M.carrier) (b : N.carrier) :
    DifferentiableAt ℂ
      (fun z : M.model => centered R (F a b) (F (fromCenter M a z) b)) 0 := by
  have di : ContDiffAt ℂ 2 (fun z : M.model => (z,(0 : N.model))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have d : ContDiffAt ℂ 2
      (pairChart M N R F a b ∘ (fun z : M.model => (z,(0 : N.model)))) 0 := by
    refine ContDiffAt.comp (0 : M.model) ?_ di
    exact (h.2 a b).self_of_nhds
  change ContDiffAt ℂ 2 (fun z : M.model =>
      centered R (F a b) (F (fromCenter M a z) (fromCenter N b 0))) 0 at d
  simpa only [fromCenter_zero] using d.differentiableAt (by decide)

lemma second_slot {M N R : ComplexManifold.{u}}
    {F : M.carrier → N.carrier → R.carrier} (h : HolomorphicBinary M N R F)
    (a : M.carrier) (b : N.carrier) :
    DifferentiableAt ℂ
      (fun z : N.model => centered R (F a b) (F a (fromCenter N b z))) 0 := by
  have di : ContDiffAt ℂ 2 (fun z : N.model => ((0 : M.model),z)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have d : ContDiffAt ℂ 2
      (pairChart M N R F a b ∘ (fun z : N.model => ((0 : M.model),z))) 0 := by
    refine ContDiffAt.comp (0 : N.model) ?_ di
    exact (h.2 a b).self_of_nhds
  change ContDiffAt ℂ 2 (fun z : N.model =>
      centered R (F a b) (F (fromCenter M a 0) (fromCenter N b z))) 0 at d
  simpa only [fromCenter_zero] using d.differentiableAt (by decide)

section Action

variable (G : ComplexManifold.{u}) [Group G.carrier]

abbrev HolomorphicProduct := HolomorphicBinary G G G (fun g h => g * h)

def unitProduct (w : G.model × G.model) : G.model :=
  centered G 1 (fromCenter G 1 w.1 * fromCenter G 1 w.2)

def conjugationAt (g : G.carrier) (z : G.model) : G.model :=
  centered G 1 (g * fromCenter G 1 z * g⁻¹)

def adjointD (g : G.carrier) : G.model →L[ℂ] G.model :=
  fderiv ℂ (conjugationAt G g) 0

lemma conjugation_diff (hG : HolomorphicProduct G) (g : G.carrier) :
    DifferentiableAt ℂ (conjugationAt G g) 0 := by
  let l : G.model → G.model := fun z => centered G g (g * fromCenter G 1 z)
  let r : G.model → G.model := fun z => centered G 1 (fromCenter G g z * g⁻¹)
  have dl : DifferentiableAt ℂ l 0 := by
    simpa only [l, mul_one] using second_slot hG g (1 : G.carrier)
  have dr : DifferentiableAt ℂ r 0 := by
    simpa only [r, mul_inv_cancel] using first_slot hG g g⁻¹
  have l0 : l 0 = 0 := by
    simp only [l, fromCenter_zero, mul_one, centered_self]
  have dr' : DifferentiableAt ℂ r (l 0) := by
    rw [l0]
    exact dr
  have lim : Tendsto (fun z => g * fromCenter G 1 z) (𝓝 (0 : G.model))
      (𝓝 (g * 1)) :=
    pair_limit hG tendsto_const_nhds (fromCenter_limit G 1)
  rw [mul_one] at lim
  have e : conjugationAt G g =ᶠ[𝓝 (0 : G.model)] (r ∘ l) := by
    filter_upwards [near_source G g lim] with z hz
    simp only [Function.comp_apply, l, r, conjugationAt,
      fromCenter_centered G g _ hz]
  exact ((dr'.comp 0 dl).hasFDerivAt.congr_of_eventuallyEq e).differentiableAt

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

abbrev HolomorphicActionOps := HolomorphicBinary G Y Y (fun g y => g • y)

def orbitAt (y : Y.carrier) (z : G.model) : Y.model :=
  centered Y y (fromCenter G 1 z • y)

def translateAt (g : G.carrier) (y : Y.carrier) (z : Y.model) : Y.model :=
  centered Y (g • y) (g • fromCenter Y y z)

def fiberD (g : G.carrier) (y : Y.carrier) : Y.model →L[ℂ] Y.model :=
  fderiv ℂ (translateAt G Y g y) 0

lemma action_near (hY : HolomorphicActionOps G Y) (y : Y.carrier) :
    ∀ᶠ w in 𝓝 ((0 : G.model),(0 : Y.model)),
      ContDiffAt ℂ 2 (actionAt G Y y) w := by
  have e : pairChart G Y Y (fun g b => g • b) (1 : G.carrier) y =
      actionAt G Y y := by
    funext w
    simp only [pairChart, actionAt_apply, one_smul]
  rw [← e]
  exact hY.2 (1 : G.carrier) y

lemma action_diff (hY : HolomorphicActionOps G Y) (y : Y.carrier) :
    ContDiffAt ℂ 2 (actionAt G Y y) (0,0) :=
  (action_near G Y hY y).self_of_nhds

lemma orbit_sign (hY : HolomorphicActionOps G Y) (y : Y.carrier) (a : G.model) :
    fderiv ℂ (orbitAt G Y y) 0 (-a) = tau (actionAt G Y y) 0 a := by
  have e : (fun w : G.model => actionAt G Y y (w,0)) = orbitAt G Y y := by
    funext w
    change centered Y y (fromCenter G 1 w • fromCenter Y y 0) =
      centered Y y (fromCenter G 1 w • y)
    rw [fromCenter_zero]
  rw [← e]
  exact negative_slice (actionAt G Y y) (0 : Y.model) a
    ((action_diff G Y hY y).differentiableAt (by decide))

lemma tau_one (hG : HolomorphicProduct G) (a : G.model) :
    tau (actionAt G G (1 : G.carrier)) 0 a = -a := by
  have e : orbitAt G G (1 : G.carrier) =ᶠ[𝓝 (0 : G.model)]
      (ContinuousLinearMap.id ℂ G.model) := by
    filter_upwards [centered_fromCenter G (1 : G.carrier)] with z hz
    change centered G 1 (fromCenter G 1 z * 1) = z
    rwa [mul_one]
  have d : fderiv ℂ (orbitAt G G (1 : G.carrier)) 0 =
      fderiv ℂ (ContinuousLinearMap.id ℂ G.model) 0 := e.fderiv_eq
  rw [← orbit_sign G G hG (1 : G.carrier) a, d]
  exact DFunLike.congr_fun (ContinuousLinearMap.id ℂ G.model).hasFDerivAt.fderiv (-a)

/-- Differentiate the equivariance identity for the orbit map. -/
lemma tau_transforms (hG : HolomorphicProduct G) (hY : HolomorphicActionOps G Y)
    (g : G.carrier) (y : Y.carrier) (a : G.model) :
    fiberD G Y g y (tau (actionAt G Y y) 0 a) =
      tau (actionAt G Y (g • y)) 0 (adjointD G g a) := by
  have tg : Tendsto (fun z => g * fromCenter G 1 z) (𝓝 (0 : G.model))
      (𝓝 (g * 1)) :=
    pair_limit hG tendsto_const_nhds (fromCenter_limit G 1)
  have tc : Tendsto (fun z => g * fromCenter G 1 z * g⁻¹) (𝓝 (0 : G.model))
      (𝓝 (g * 1 * g⁻¹)) :=
    pair_limit hG tg tendsto_const_nhds
  rw [mul_one, mul_inv_cancel] at tc
  have ty : Tendsto (fun z => fromCenter G 1 z • y) (𝓝 (0 : G.model))
      (𝓝 ((1 : G.carrier) • y)) :=
    pair_limit hY (fromCenter_limit G 1) tendsto_const_nhds
  rw [one_smul] at ty
  have germ : (translateAt G Y g y ∘ orbitAt G Y y) =ᶠ[𝓝 (0 : G.model)]
      (orbitAt G Y (g • y) ∘ conjugationAt G g) := by
    filter_upwards [near_source Y y ty, near_source G (1 : G.carrier) tc]
      with z hy hc
    simp only [Function.comp_apply, translateAt, orbitAt, conjugationAt,
      fromCenter_centered Y y _ hy, fromCenter_centered G 1 _ hc,
      mul_smul, inv_smul_smul]
  have do' (b : Y.carrier) : DifferentiableAt ℂ (orbitAt G Y b) 0 := by
    change DifferentiableAt ℂ
      (fun z : G.model => centered Y b (fromCenter G 1 z • b)) 0
    simpa only [one_smul] using first_slot hY (1 : G.carrier) b
  have dt : DifferentiableAt ℂ (translateAt G Y g y) 0 := second_slot hY g y
  have h₁ : HasFDerivAt (translateAt G Y g y)
      (fderiv ℂ (translateAt G Y g y) 0) (orbitAt G Y y 0) := by
    rw [show orbitAt G Y y 0 = 0 by
      simp only [orbitAt, fromCenter_zero, one_smul, centered_self]]
    exact dt.hasFDerivAt
  have h₂ : HasFDerivAt (orbitAt G Y (g • y))
      (fderiv ℂ (orbitAt G Y (g • y)) 0) (conjugationAt G g 0) := by
    rw [show conjugationAt G g 0 = 0 by
      simp only [conjugationAt, fromCenter_zero, mul_one, mul_inv_cancel, centered_self]]
    exact (do' (g • y)).hasFDerivAt
  have eq : fderiv ℂ (translateAt G Y g y ∘ orbitAt G Y y) 0 =
      fderiv ℂ (orbitAt G Y (g • y) ∘ conjugationAt G g) 0 := germ.fderiv_eq
  rw [(h₁.comp 0 (do' y).hasFDerivAt).fderiv,
      (h₂.comp 0 (conjugation_diff G hG g).hasFDerivAt).fderiv] at eq
  have e := DFunLike.congr_fun eq (-a)
  change fderiv ℂ (translateAt G Y g y) 0 (fderiv ℂ (orbitAt G Y y) 0 (-a)) =
    fderiv ℂ (orbitAt G Y (g • y)) 0 (fderiv ℂ (conjugationAt G g) 0 (-a)) at e
  rw [map_neg (fderiv ℂ (conjugationAt G g) 0) a,
    orbit_sign G Y hY y a,
    orbit_sign G Y hY (g • y) (fderiv ℂ (conjugationAt G g) 0 a)] at e
  exact e

variable [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

lemma bracket_image (hG : HolomorphicProduct G) (hY : HolomorphicActionOps G Y)
    (y : Y.carrier) (a b : G.model) :
    fieldBracket (fun z => tau (actionAt G Y y) z a)
      (fun z => tau (actionAt G Y y) z b) 0 =
    tau (actionAt G Y y) 0 (algebraBracket (unitProduct G) a b) := by
  have hm : ContDiffAt ℂ 2 (unitProduct G) (0,0) := by
    have e : pairChart G G G (fun g h => g * h) (1 : G.carrier) 1 =
        unitProduct G := by
      funext w
      simp only [pairChart, unitProduct, one_mul]
    rw [← e]
    exact (hG.2 (1 : G.carrier) (1 : G.carrier)).self_of_nhds
  refine signed_action_bracket (unitProduct G) (actionAt G Y y) 0 hm
    (action_diff G Y hY y) ?_ ?_ ?_ a b
  · simp only [actionAt_apply, fromCenter_zero, one_smul, centered_self]
  · filter_upwards [centered_fromCenter G (1 : G.carrier)] with z hz
    simpa only [unitProduct, fromCenter_zero, one_mul, id_eq] using hz
  · have ty : Tendsto (fun z => fromCenter G 1 z • y) (𝓝 (0 : G.model))
        (𝓝 ((1 : G.carrier) • y)) :=
      pair_limit hY (fromCenter_limit G 1) tendsto_const_nhds
    rw [one_smul] at ty
    filter_upwards [near_source G (1 : G.carrier) (fromCenter_limit G 1),
      near_source Y y ty] with g hg hy
    have tm : Tendsto (fun z => fromCenter G 1 z * fromCenter G 1 g)
        (𝓝 (0 : G.model)) (𝓝 ((1 : G.carrier) * fromCenter G 1 g)) :=
      pair_limit hG (fromCenter_limit G 1) tendsto_const_nhds
    rw [one_mul] at tm
    have hs : ∀ᶠ w in 𝓝 (fromCenter G 1 g),
        w ∈ (chartAt G.model (1 : G.carrier)).source :=
      (chartAt G.model (1 : G.carrier)).open_source.mem_nhds hg
    filter_upwards [tm.eventually hs] with z hz
    simp only [unitProduct, actionAt_apply, fromCenter_zero,
      fromCenter_centered G 1 _ hz, fromCenter_centered Y y _ hy, mul_smul]

end Action

end NzLean.NonlinearHarmonicMetrics.Lemma54
end
