import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalBeltramiGraph
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Positivity

/-! # Small smooth Beltrami coefficients with real parameters

Scaling the base and fiber simultaneously makes the graph coefficient
arbitrarily small, to any prescribed finite order on the whole unit ball.
Its vertical compatibility equation is preserved exactly. -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

section Dilation

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem dilation_norm {f : E → F} {U : Set E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (p x : E) (r : ℝ) (hx : p + r • x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (p + r • y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (p + r • x)‖ * ‖r‖ ^ j := by
  let V := (fun z => p + z) ⁻¹' U
  let g : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  let h : E → F := fun z => f (p + z)
  have ov : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  have og : IsOpen (g ⁻¹' V) := ov.preimage g.continuous
  have hh : ContDiffOn ℝ ∞ h V :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (fun _ hz => hz)
  have hz : g x ∈ V := hx
  have ex := g.iteratedFDerivWithin_comp_right hh ov.uniqueDiffOn og.uniqueDiffOn
    hz (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j og (show x ∈ g ⁻¹' V from hz),
    iteratedFDerivWithin_of_isOpen j ov hz] at ex
  change ‖iteratedFDeriv ℝ j (h ∘ g) x‖ ≤ _
  rw [ex]
  have bd : ‖g‖ ≤ ‖r‖ := by
    refine g.opNorm_le_bound (norm_nonneg _) fun y => ?_
    exact (norm_smul r y).le
  refine ((iteratedFDeriv ℝ j h (g x)).norm_compContinuousLinearMap_le
    (fun _ => g)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold h
  rw [iteratedFDeriv_comp_add_left]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg g) bd j) (norm_nonneg _)

/-- Dilation of the full coordinate domain. The derivatives include all
base derivatives as well as all vertical derivatives. -/
theorem dilation_small {f : E → F} {p : E} {U : Set E} (ho : IsOpen U)
    (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hz : f p = 0)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : E, ‖x‖ ≤ 1 → p + r • x ∈ U ∧
      ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j (fun y => f (p + r • y)) x‖ < ε := by
  have atp := ho.contDiffOn_iff.mp hf hp
  have small (j : ℕ) : ∀ᶠ z : ℝ × E in 𝓝 (0,p),
      ‖iteratedFDeriv ℝ j f z.2‖ * ‖z.1‖ ^ j < ε := by
    have c : ContinuousAt (fun z : ℝ × E =>
        ‖iteratedFDeriv ℝ j f z.2‖ * ‖z.1‖ ^ j) (0,p) :=
      ((atp.continuousAt_iteratedFDeriv (k := j) (by simp)).comp
        continuousAt_snd).norm.mul (continuousAt_fst.norm.pow j)
    have l : ‖iteratedFDeriv ℝ j f p‖ * ‖(0:ℝ)‖ ^ j < ε := by
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero,hz,norm_zero,zero_mul] using he
      | succ j => simpa using he
    exact c.eventually (gt_mem_nhds l)
  have all : ∀ᶠ z : ℝ × E in 𝓝 (0,p), z.2 ∈ U ∧
      ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j f z.2‖ * ‖z.1‖ ^ j < ε := by
    have h : ∀ᶠ z : ℝ × E in 𝓝 (0,p), ∀ j ∈ Finset.range (k+1),
        ‖iteratedFDeriv ℝ j f z.2‖ * ‖z.1‖ ^ j < ε :=
      (eventually_all_finset (Finset.range (k+1))).mpr fun j _ => small j
    filter_upwards [h, (ho.preimage (continuous_snd (X := ℝ))).mem_nhds
      (show ((0,p) : ℝ × E) ∈ Prod.snd ⁻¹' U from hp)] with z h1 h2
    exact ⟨h2,fun j hj => h1 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp all
  obtain ⟨r,hr,hrδ⟩ := exists_between hδ
  refine ⟨r,hr,?_⟩
  intro x hx
  have inball : (r,p+r • x) ∈ ball ((0,p) : ℝ × E) δ := by
    rw [Metric.mem_ball, Prod.dist_eq,max_lt_iff,dist_zero_right, Real.norm_eq_abs,
      abs_of_pos hr,dist_eq_norm,add_sub_cancel_left,norm_smul, Real.norm_eq_abs,abs_of_pos hr]
    exact ⟨hrδ,lt_of_le_of_lt (mul_le_of_le_one_right hr.le hx) hrδ⟩
  have h := sub inball
  exact ⟨h.1,fun j hj => lt_of_le_of_lt (dilation_norm ho hf p x r h.1 j) (h.2 j hj)⟩

end Dilation

variable {n m : ℕ} {K : EndR m} {A : Field n m} {p x : TotalModel n m}
    {r : ℝ}

theorem dilation_derivative (ha : DifferentiableAt ℝ A (p + r • x))
    (u : TotalModel n m) :
    fderiv ℝ (fun y => A (p + r • y)) x u = r • fderiv ℝ A (p + r • x) u := by
  have t := (hasFDerivAt_const p x (𝕜 := ℝ)).add
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  have d := ha.hasFDerivAt.comp x t
  have e := congrArg (fun L : TotalModel n m →L[ℝ] EndR m => L u) d.fderiv
  simp only [ContinuousLinearMap.comp_apply,zero_add,smul_apply,
    ContinuousLinearMap.id_apply,map_smul] at e
  exact e

theorem Compatible.dilation (hc : Compatible K A (p + r • x))
    (ha : DifferentiableAt ℝ A (p + r • x)) :
    Compatible K (fun y => A (p + r • y)) x := by
  intro v w
  have e := congrArg (fun v => r • v) (hc v w)
  unfold minus plus at e ⊢
  simp only [dilation_derivative ha,smul_apply,map_smul,
    ← smul_add,← smul_sub]
  exact e

/-- The small coefficients and their compatibility on a full product
neighborhood of the center. All bounds hold on the closed unit ball. -/
def SmallGraph (K : EndR m) (A : Field n m) (k : ℕ) (ε : ℝ) : Prop :=
  A 0 = 0 ∧ ∀ x : TotalModel n m, ‖x‖ ≤ 1 →
    ContDiffAt ℝ ∞ A x ∧ (∀ v, A x (K v) = -K (A x v)) ∧
    (∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j A x‖ < ε) ∧
    Compatible K A x ∧
    ∀ v w, ‖minus K A x v w - minus K A x w v‖ ≤
      4 * ‖K‖ * ‖fderiv ℝ A x‖ * ‖A x‖ * ‖v‖ * ‖w‖

universe u

variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ, TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ, Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ, Coord m) ∞ Y]
  {f : X → S}

/-- Local normal form for any actual tensor and any finite order. The
last equivalence acts on arbitrary vertical differentials, so in particular
it applies to the vertical differential of a proposed coordinate map. -/
theorem verticalBeltramiScale (P : ComplexBundle n m Y f) (i : S × Y)
    (hp : p ∈ (P.chart i).target) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    let K := P.J i p
    ∃ r : ℝ, 0 < r ∧
      let J := fun x => P.J i (p + r • x)
      let A := fun x => graph K (J x)
      SmallGraph K A k ε ∧
      ∀ x : TotalModel n m, ‖x‖ ≤ 1 → p + r • x ∈ (P.chart i).target ∧
        (frame K (J x)).IsInvertible ∧
        (∀ v, J x (v + A x v) = K v + A x (K v)) ∧
        ∀ D, (∀ v, equation K (A x) D v = 0) ↔ ∀ v, D (J x v) = Complex.I • D v := by
  intro K
  let A := fun z => graph K (P.J i z)
  have hJ : ContDiffOn ℝ ∞ (P.J i) (P.chart i).target :=
    (P.chart i).open_target.contDiffOn_iff.mpr (fun _ hz => P.smooth_J i _ hz)
  obtain ⟨zero,V,sub,ov,pv,sm,hv⟩ :=
    local_graph (P.chart i).open_target hp hJ (P.square_J i) (P.integrable i) he
  obtain ⟨r,hr,small⟩ := dilation_small ov pv sm zero k he
  refine ⟨r,hr,?_,?_⟩
  · refine ⟨?_,?_⟩
    · simpa only [smul_zero, add_zero] using zero
    intro x hx
    obtain ⟨inV,bd⟩ := small x hx
    obtain ⟨_,_,anti,_,ok,_⟩ := hv _ inV
    have ha : ContDiffAt ℝ ∞ A (p + r • x) := ov.contDiffOn_iff.mp sm inV
    have ok' := ok.dilation (p := p) (x := x) (r := r) (ha.differentiableAt (by simp))
    have cc : ContDiffAt ℝ ∞ (fun z => p + r • z) x :=
      contDiffAt_const.add (show ContDiffAt ℝ ∞ (r • ContinuousLinearMap.id ℝ
        (TotalModel n m) : TotalModel n m →L[ℝ] TotalModel n m) x from
        (r • ContinuousLinearMap.id ℝ (TotalModel n m)).contDiff.contDiffAt)
    have da : ContDiffAt ℝ ∞ (A ∘ fun z => p + r • z) x :=
      ContDiffAt.comp x (g := A) ha cc
    exact ⟨da,anti,bd,ok',ok'.bound⟩
  · intro x hx
    have hy := (small x hx).1
    obtain ⟨_,hi,_,hch,_,pde⟩ := hv _ hy
    exact ⟨sub hy,hi,hch,pde⟩

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
end
