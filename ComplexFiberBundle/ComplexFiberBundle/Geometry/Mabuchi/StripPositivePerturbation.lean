import ComplexFiberBundle.Geometry.Mabuchi.StripOverlap
import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.Mabuchi.StripMetric
import ComplexFiberBundle.Geometry.Mabuchi.RoofPartition
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y}

open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private complexLinearDerivative secondChain from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
open private stripChange change_first change_second complex_change_second from ComplexFiberBundle.Geometry.Mabuchi.StripOverlap

theorem StrictMixed.transfer {a : ℝ → Y → ℝ} (hΩ : Kahler Ω) (c d : Patch n Y) (t : ℝ)
    {z w : Coord n} (hz : z ∈ c.dom) (hw : w ∈ d.dom) (he : c.param z = d.param w)
    (hs : ContDiffAt ℝ ∞ (localPath d a) (t,w)) (hm : StrictMixed Ω d (localPath d a) (t,w)) :
    StrictMixed Ω c (localPath c a) (t,z) := by
  obtain ⟨r,hr,hr'⟩ := patchInverse d
  let g := r ∘ c.param
  have he' : g z = w := by rw [show g z = r (c.param z) from rfl, he, hr w hw]
  have hy : c.param z ∈ d.param '' d.dom := ⟨w,hw,he.symm⟩
  have hg : DifferentiableAt ℂ g z := mdifferentiableAt_iff_differentiableAt.mp
    ((hr' _ hy).2.2.comp z (c.hol z hz))
  have hg' : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x) := by
    filter_upwards [(c.hol z hz).continuousAt.tendsto (d.openImage.mem_nhds hy)] with x hx
    exact (hr' _ hx).2.1.symm
  subst w
  have eg : localPath c a =ᶠ[𝓝 (t,z)] localPath d a ∘ stripChange g := by
    filter_upwards [(continuousAt_snd (p := (t,z))).tendsto.eventually hg'] with q hq
    exact congrArg (a q.1) hq
  have hh := overlap_holomorphic c d hz hw hg hg'
  have hgc := contDiffAt_of_eventually_differentiableAt hh
  have ht : ContDiffAt ℝ ∞ (stripChange g) (t,z) :=
    contDiffAt_fst.prodMk (hgc.comp (t,z) (f := Prod.snd) contDiffAt_snd)
  intro R S v hv
  have hne : R ≠ 0 ∨ S ≠ 0 ∨ fderiv ℝ g z v ≠ 0 := by
    refine hv.imp_right (Or.imp_right fun hv he₀ => ?_)
    have hpos := ((hΩ.1 c).2.2 z hz).2.2.1 v hv
    rw [hΩ.2 c d z g hz hw hg hg',he₀,map_zero] at hpos
    exact lt_irrefl _ hpos
  have hneg : ((0:ℝ), -fderiv ℝ (fderiv ℝ g) z v v) =
      - ((0:ℝ), fderiv ℝ (fderiv ℝ g) z v v) := by simp
  rw [eg.fderiv.fderiv_eq,
    secondChain (localPath d a) (stripChange g) (t,z) hs ht,
    secondChain (localPath d a) (stripChange g) (t,z) hs ht,
    change_first (hgc.differentiableAt (by simp)),change_first (hgc.differentiableAt (by simp)),
    change_second hgc,change_second hgc,complex_change_second hgc hh,hneg,map_neg,
    hΩ.2 c d z g hz hw hg hg',complexLinearDerivative hg]
  unfold stripChange
  linarith only [hm R S (fderiv ℝ g z v) hne]

theorem strictize_hessian {f : StripPoint n → ℝ} {p : StripPoint n}
    (hf : ContDiffAt ℝ ∞ f p) (δ : ℝ) (v : StripPoint n) :
    fderiv ℝ (fderiv ℝ (fun x => (1-δ)*f x + δ*x.1^2)) p v v =
      (1-δ) * fderiv ℝ (fderiv ℝ f) p v v + δ*2*v.1^2 := by
  let B := ContinuousLinearMap.fst ℝ ℝ (Coord n)
  have h : fderiv ℝ (fun x => (1-δ)*f x + δ*x.1^2) =ᶠ[𝓝 p]
      fun x => (1-δ) • fderiv ℝ f x + δ • ((2 * x.1) • B) := by
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with x hx
    have hp : HasFDerivAt (fun z : StripPoint n => z.1^2) ((2 * x.1) • B) x := by
      simpa! only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_def] using
        ((hasDerivAt_pow 2 x.1).comp_hasFDerivAt x B.hasFDerivAt)
    exact (((hx.differentiableAt (by simp)).hasFDerivAt.const_mul (1-δ)).add
      (hp.const_mul δ)).fderiv
  have hd := ((((hf.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt).const_smul (1-δ)).add
    (((B.hasFDerivAt.const_mul 2).smul_const B).const_smul δ)
  rw [h.fderiv_eq]
  refine (congrArg (fun H : StripPoint n →L[ℝ] StripPoint n →L[ℝ] ℝ => H v v) hd.fderiv).trans ?_
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  change (1-δ) * _ + δ * (2 * v.1 * v.1) = _
  ring

private theorem strictize_real {Q H t u s C δ : ℝ}
    (hc : 1 < C) (hp : 0 < δ) (hd : δ ≤ 1) (hs : 0 < s)
    (ht : 0 ≤ t) (ht' : t+u = s) (hq : C⁻¹*u ≤ Q)
    (hl : -(δ * C⁻¹ * s) ≤ 2*Q+H) :
    0 < 2*Q+(1-δ)*H+δ*2*t := by
  have h₀ : 0 < C := by linarith
  have hi : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc.le
  have he : 0 < δ * C⁻¹ * s := by positivity
  have hu : C⁻¹ * s ≤ Q+t := by
    rw [← ht',mul_add]
    exact (add_le_add (mul_le_of_le_one_left ht hi) hq).trans_eq (add_comm _ _)
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd)
  linarith only [h₁,he,mul_nonneg hp.le he.le,mul_le_mul_of_nonneg_left hu hp.le]

variable {U : ℝ → Y → ℝ} {V : ℕ → ℝ → Y → ℝ}

private theorem strictize_compact (hΩ : Kahler Ω) (c : Patch n Y) {K : Set (Coord n)}
    (hk : IsCompact K) (hs : K ⊆ c.dom)
    (h : LocalApproximation (Ω c) (localPath c U) K (fun j => localPath c (V j)))
    {δ : ℝ} (hp : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ j in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K,
      StrictMixed Ω c (localPath c (fun t y => (1-δ)*V j t y + δ*t^2)) p := by
  obtain ⟨C,hC,hb⟩ := stripMetric_bounds hΩ c hk hs
  have hc : 0 < C := by linarith
  filter_upwards [h.lower (δ * C⁻¹) (by positivity)] with j hj
  intro p hP r s w hw
  have hpos : 0 < r^2 + s^2 + ‖w‖^2 := by
    rcases hw with hr|hs|hw
    · positivity
    · positivity
    · positivity
  have hq := (hb p.2 hP.2 0 w).1
  simp only [stripMetric,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at hq
  have hl := hj p hP r s w
  unfold mixedValue at hl
  rw [add_assoc (2*_)] at hl
  have ht := strictize_real hC hp hd hpos (add_nonneg (sq_nonneg r) (sq_nonneg s)) rfl hq hl
  change 0 < 2 * Ω c p.2 w (Complex.I • w) +
    fderiv ℝ (fderiv ℝ (fun x => (1-δ)*localPath c (V j) x + δ*x.1^2)) p (r,w) (r,w) +
    fderiv ℝ (fderiv ℝ (fun x => (1-δ)*localPath c (V j) x + δ*x.1^2)) p
      (s,Complex.I • w) (s,Complex.I • w)
  rw [strictize_hessian (h.smooth j p hP),strictize_hessian (h.smooth j p hP)]
  dsimp only
  linarith only [ht]

/-- A fixed positive weight gives strict positivity globally for all
sufficiently late terms, using finitely many smaller coordinate balls. -/
theorem strictize_eventually [BorelSpace Y] [CompactSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (hΩ : Kahler Ω)
    (hs : ∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (V j)) p)
    (h : ∀ (c : Patch n Y) (K : Set (Coord n)), IsCompact K → K ⊆ c.dom →
      LocalApproximation (Ω c) (localPath c U) K (fun j => localPath c (V j)))
    {δ : ℝ} (hp : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ j in atTop, ∀ c : Patch n Y, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ c.dom,
      StrictMixed Ω c (localPath c (fun t y => (1-δ)*V j t y+δ*t^2)) p := by
  classical
  have ha (y : Y) : ∃ (c : Patch n Y) (z : Coord n) (r : ℝ),
      0 < r ∧ closedBall z r ⊆ c.dom ∧ c.param z = y := by
    obtain ⟨c,z,hz,he⟩ := patchCover (n:=n) y
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hz)
    exact ⟨c,z,r,hr,hs,he⟩
  choose c z r hr hK he using ha
  let B (y : Y) := (c y).param '' ball (z y) (r y)
  have ho (y : Y) : IsOpen (B y) :=
    RoofPartition.open_image _ _ isOpen_ball (ball_subset_closedBall.trans (hK y))
  obtain ⟨I,hi⟩ := isCompact_univ.elim_finite_subcover B ho (by
    intro y _
    exact mem_iUnion.mpr ⟨y,z y,mem_ball_self (hr y),he y⟩)
  let K (y : Y) := closedBall (z y) (r y)
  have hc (y : Y) : IsCompact (K y) := isCompact_closedBall _ _
  have hall : ∀ᶠ j in atTop, ∀ y ∈ I, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K y,
      StrictMixed Ω (c y) (localPath (c y) (fun t x => (1-δ)*V j t x+δ*t^2)) p :=
    (eventually_all_finset I).mpr fun y _ =>
      strictize_compact hΩ (c y) (hc y) (hK y) (h (c y) (K y) (hc y) (hK y)) hp hd
  filter_upwards [hall] with j hj
  rintro d ⟨t,x⟩ ⟨ht,hx⟩
  obtain ⟨y,hy,hs'⟩ := mem_iUnion₂.mp (hi (mem_univ (d.param x)))
  obtain ⟨w,hw,hw'⟩ := hs'
  have hwK : w ∈ K y := ball_subset_closedBall hw
  refine StrictMixed.transfer hΩ d (c y) t hx (hK y hwK) hw'.symm ?_
    (hj y hy (t,w) ⟨ht,hwK⟩)
  exact (contDiffAt_const.mul (hs j (c y) (t,w) (hK y hwK))).add
    (contDiffAt_const.mul (contDiffAt_fst.pow 2))

/-- A subsequence and a vanishing positive perturbation make the mixed
Levi form positive definite on the entire closed time strip. -/
theorem strictize_subseq [BorelSpace Y] [CompactSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (hΩ : Kahler Ω)
    (hs : ∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (V j)) p)
    (h : ∀ (c : Patch n Y) (K : Set (Coord n)), IsCompact K → K ⊆ c.dom →
      LocalApproximation (Ω c) (localPath c U) K (fun j => localPath c (V j))) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ (j : ℕ) (c : Patch n Y),
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ c.dom,
        StrictMixed Ω c (localPath c (fun t y =>
          (1-1/((j:ℝ)+1))*V (φ j) t y+(1/((j:ℝ)+1))*t^2)) p := by
  have ha (j : ℕ) := ((eventually_ge_atTop j).and
    (strictize_eventually hΩ hs h (δ:=1/((j:ℝ)+1)) (by positivity)
      (div_le_self zero_le_one (by simp)))).exists
  choose φ hφ hφ' using ha
  exact ⟨φ,tendsto_atTop_mono hφ tendsto_id,hφ'⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
