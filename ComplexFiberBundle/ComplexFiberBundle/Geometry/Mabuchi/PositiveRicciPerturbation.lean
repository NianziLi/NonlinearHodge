import ComplexFiberBundle.Geometry.Mabuchi.RicciDensityChange

noncomputable section
open Set Filter
open scoped Classical ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y}

/-- Ricci form in the convention of scalar, extended by zero off each
coordinate patch, just as in LocalKahler. -/
def ricciForm (Ω : Forms n Y) : Forms n Y := fun c x =>
  if x ∈ c.dom then -curv (logDens (Ω c)) x else 0

theorem ricciForm_apply (Ω : Forms n Y) (c : Patch n Y) {x : Coord n}
    (hx : x ∈ c.dom) (a b : Coord n) :
    ricciForm Ω c x a b = -curv (logDens (Ω c)) x a b := by
  simp only [ricciForm,ite_eq_left hx,neg_apply]

theorem ricciForm_change (hΩ : Kahler Ω) (c d : Patch n Y) (x : Coord n)
    (g : Coord n → Coord n) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z))
    (a b : Coord n) :
    ricciForm Ω c x a b =
      ricciForm Ω d (g x) (fderiv ℝ g x a) (fderiv ℝ g x b) := by
  rw [ricciForm_apply Ω c hx,ricciForm_apply Ω d hy,logDens_curv_change hΩ c d x g hx hy hg he]

/-- Smooth real alternating coefficients of type (1,1), with zero
cyclic exterior derivative. -/
theorem ricciForm_closed (hΩ : Kahler Ω) (c : Patch n Y) :
    let R := ricciForm Ω c
    ContDiffOn ℝ ∞ R c.dom ∧ (∀ x, x ∉ c.dom → R x = 0) ∧
      ∀ x ∈ c.dom, (∀ a, R x a a = 0) ∧
      (∀ a b, R x (Complex.I • a) (Complex.I • b) = R x a b) ∧
      ∀ a b d, fderiv ℝ R x a b d + fderiv ℝ R x b d a + fderiv ℝ R x d a b = 0 := by
  intro R
  have he (x : Coord n) (hx : x ∈ c.dom) :
      R =ᶠ[𝓝 x] -curv (logDens (Ω c)) := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    exact ite_eq_left hz
  refine ⟨?_,fun x hx => by simp [R,ricciForm,hx],?_⟩
  · intro x hx
    exact (((curv_smooth (density_log_smooth hΩ c hx)).neg).congr_of_eventuallyEq
      (he x hx)).contDiffWithinAt
  intro x hx
  have h := density_log_smooth hΩ c hx
  refine ⟨?_,?_,?_⟩
  · intro a
    simp [R,ricciForm_apply Ω c hx,curv_apply]
  · intro a b
    rw [(he x hx).self_of_nhds]
    simp only [Pi.neg_apply,neg_apply,curv_apply]
    exact congrArg Neg.neg (curvature_type h a b)
  · intro a b d
    have hd := ((curv_smooth h).differentiableAt (by simp)).hasFDerivAt.neg
    rw [(he x hx).fderiv_eq,hd.fderiv]
    let D := fderiv ℝ (curv (logDens (Ω c))) x
    change -(D a b d) + -(D b d a) + -(D d a b) = 0
    unfold D
    linarith only [curv_closed h a b d]

theorem ricci_line_apply (Ω : Forms n Y) (t : ℝ) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) (v w : Coord n) :
    (Ω + t • ricciForm Ω) c x v w = Ω c x v w - t * curv (logDens (Ω c)) x v w := by
  simp only [Pi.add_apply,Pi.smul_apply,add_apply,smul_apply,smul_eq_mul,ricciForm_apply Ω c hx,
    mul_neg,sub_eq_add_neg]

private theorem ricci_line_change (hΩ : Kahler Ω) (t : ℝ)
    (c d : Patch n Y) (x : Coord n) (g : Coord n → Coord n)
    (hx : x ∈ c.dom) (hy : g x ∈ d.dom) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) (v w : Coord n) :
    (Ω + t • ricciForm Ω) c x v w =
      (Ω + t • ricciForm Ω) d (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  simp only [Pi.add_apply,Pi.smul_apply,add_apply,smul_apply,smul_eq_mul,
    hΩ.2 c d x g hx hy hg he,ricciForm_change hΩ c d x g hx hy hg he]

private theorem kahler_of_positive_ricci_line (hΩ : Kahler Ω) (t : ℝ)
    (hp : ∀ (c : Patch n Y), ∀ x ∈ c.dom, ∀ v : Coord n, v ≠ 0 →
      0 < (Ω + t • ricciForm Ω) c x v (Complex.I • v)) :
    Kahler (Ω + t • ricciForm Ω) := by
  refine ⟨fun c => ?_,ricci_line_change hΩ t⟩
  obtain ⟨hs,hz,hl⟩ := hΩ.1 c
  obtain ⟨hr,hrz,hrl⟩ := ricciForm_closed hΩ c
  refine ⟨hs.add (hr.const_smul t),?_,?_⟩
  · intro z h
    ext a b
    simp [hz z h,hrz z h,smul_apply]
  intro x hx
  obtain ⟨ha,hj,_,hc⟩ := hl x hx
  obtain ⟨hra,hrj,hrc⟩ := hrl x hx
  refine ⟨?_,?_,hp c x hx,?_⟩
  · intro a
    simp only [Pi.add_apply,Pi.smul_apply,add_apply,smul_apply,ha,hra,smul_zero,add_zero]
  · intro a b
    simp only [Pi.add_apply,Pi.smul_apply,add_apply,smul_apply,hj,hrj]
  · intro a b d
    have h₀ := (hs.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
    have h₁ := (hr.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
    have hd := h₀.hasFDerivAt.add (h₁.hasFDerivAt.const_smul t)
    change fderiv ℝ (Ω c + t • ricciForm Ω c) x a b d + _ + _ = 0
    simp only [Pi.add_apply,Pi.smul_apply,hd.fderiv,add_apply,smul_apply,smul_eq_mul]
    linear_combination hc a b d + t * hrc a b d

private theorem smooth_scale {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → ℝ} {g : W → F} {x : W}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => f z • g z) x := hf.smul hg

variable [BorelSpace Y] [CompactSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- A common open interval around zero works for all tangent vectors in
all charts. There is no positivity assumption on the Ricci form. -/
theorem ricciLine_near_zero (hΩ : Kahler Ω) :
    ∀ᶠ t : ℝ in 𝓝 0, Kahler (Ω + t • ricciForm Ω) := by
  let ρ := fun (_ t : ℝ) => Ω + t • ricciForm Ω
  have hs (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × Coord n => ρ q.1.1 q.1.2 c q.2) (univ ×ˢ c.dom) := by
    intro q hq
    have h₀ := ((hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hq.2)).comp q contDiffAt_snd
    have h₁ := ((ricciForm_closed hΩ c).1.contDiffAt (c.openDom.mem_nhds hq.2)).comp q
      contDiffAt_snd
    exact (h₀.add (smooth_scale contDiffAt_fst.snd h₁)).contDiffWithinAt
  have hz (b t : ℝ) (h : (b,t) ∈ ({(0,0)} : Set (ℝ × ℝ))) : Kahler (ρ b t) := by
    have ht : t = 0 := congrArg Prod.snd (show (b,t) = (0,0) from h)
    have h0 : ρ b t = Ω := by
      funext c z
      ext v w
      simp [ρ,ht,smul_apply]
    exact h0.symm ▸ hΩ
  obtain ⟨D,hD,hi,_,hp⟩ := shrink_positive isOpen_univ (subset_univ _) (ρ := ρ) hs
    (fun _ t _ => ricci_line_change hΩ t) hz
  have hc : Continuous (fun t : ℝ => ((0 : ℝ),t)) := continuous_const.prodMk continuous_id
  have ho : ∀ᶠ t : ℝ in 𝓝 0, ((0 : ℝ),t) ∈ D :=
    hc.continuousAt.eventually (hD.eventually_mem (hi (by simp)))
  exact ho.mono fun t ht => kahler_of_positive_ricci_line hΩ t (hp 0 t ht)

theorem positiveRicciPerturbation (hΩ : Kahler Ω) :
    ∃ (ε : ℝ) (R : Forms n Y), 0 < ε ∧ Kahler R ∧
      ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
        R c z a b = Ω c z a b - ε * curv (logDens (Ω c)) z a b := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, Kahler (Ω + t • ricciForm Ω) :=
    (ricciLine_near_zero hΩ).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,hR⟩ := (eventually_mem_nhdsWithin.and hp).exists
  exact ⟨ε,Ω + ε • ricciForm Ω,hε,hR,fun c _ hx => ricci_line_apply Ω ε c hx⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
