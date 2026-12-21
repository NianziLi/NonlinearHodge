import NonlinearBKNMorphism.Analysis.HarmonicMaps.CoordinateIntegration

/-!
Li–Sheng, §5. A coordinate proof of the compactly supported divergence
theorem. A vector density P has components ρ Xᵃ in each chart. Its
transformation law is tested against differentials of scalar functions.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

abbrev Current (S : Type*) (d : ℕ) := S → Fin d → Rn d → ℝ

namespace MetricAtlas
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {σ : Measure S}
  {d : ℕ} (A : MetricAtlas d σ)

def SmoothCurrent (P : Current S d) : Prop :=
  ∀ i a z, z ∈ (A.c i).target → ContDiffAt ℝ ∞ (P i a) z

def divAt (P : Current S d) (i : S) (z : Rn d) : ℝ :=
  (A.rho i z)⁻¹ * ∑ a, fderiv ℝ (P i a) z (axis a)

def divIn (P : Current S d) (i s : S) : ℝ := A.divAt P i (A.c i s)

def divergence (P : Current S d) (s : S) : ℝ := A.divIn P s s

def rawAct (P : Current S d) (i : S) (u : S → ℝ) (z : Rn d) : ℝ :=
  (A.rho i z)⁻¹ * ∑ a, fderiv ℝ (A.pull i u) z (axis a) * P i a z

def act (P : Current S d) (i : S) (u : S → ℝ) : S → ℝ :=
  (A.c i).source.indicator (fun s => A.rawAct P i u (A.c i s))

def Compatible (P : Current S d) : Prop :=
  ∀ i j s, s ∈ (A.c i).source → s ∈ (A.c j).source →
    ∀ u, A.Smooth u → A.act P i u s = A.act P j u s

variable {P : Current S d}

lemma divContinuous (hp : A.SmoothCurrent P) (i s : S) (hs : s ∈ (A.c i).source) :
    ContinuousAt (A.divIn P i) s := by
  have hz := (A.c i).map_source hs
  have h : ContinuousAt (A.divAt P i) (A.c i s) := by
    exact ((A.rho_smooth i _ hz).continuousAt.inv₀ (A.rho_pos i _ hz).ne').mul
      (cdSum (f := fun a z => fderiv ℝ (P i a) z (axis a))
        (fun a => dirSmooth (hp i a _ hz) (axis a))).continuousAt
  exact h.comp ((A.c i).continuousAt hs)

lemma actContinuous (hp : A.SmoothCurrent P) (i : S) {u : S → ℝ} (hu : A.Smooth u)
    (s : S) (hs : s ∈ (A.c i).source) : ContinuousAt (A.act P i u) s := by
  have hz := (A.c i).map_source hs
  have h : ContinuousAt (A.rawAct P i u) (A.c i s) := by
    exact ((A.rho_smooth i _ hz).continuousAt.inv₀ (A.rho_pos i _ hz).ne').mul
      (cdSum (f := fun a z => fderiv ℝ (A.pull i u) z (axis a) * P i a z)
        (fun a => (dirSmooth (hu i _ hz) (axis a)).mul (hp i a _ hz))).continuousAt
  apply germContinuous (h.comp ((A.c i).continuousAt hs))
  filter_upwards [(A.c i).open_source.mem_nhds hs] with y hy
  exact (Set.indicator_of_mem hy (fun y : S => A.rawAct P i u (A.c i y))).symm

lemma actZero (P : Current S d) (i : S) {u : S → ℝ} {s : S}
    (hu : u =ᶠ[𝓝 s] (fun _ => 0)) : A.act P i u s = 0 := by
  by_cases hs : s ∈ (A.c i).source
  · have he : A.pull i u =ᶠ[𝓝 (A.c i s)] (fun _ => 0) := A.pullNear hs hu
    simp only [act,Set.indicator_of_mem hs,rawAct,zeroDir he,zero_mul,
      Finset.sum_const_zero,mul_zero]
  · simp [act,Set.indicator,hs]

variable [T2Space S] [BorelSpace S] [IsFiniteMeasureOnCompacts σ]

/-- Integration by parts for a test supported strictly inside one chart. -/
lemma localIBP (hp : A.SmoothCurrent P) (i : S) (u : S → ℝ)
    (hu : A.Smooth u) (hl : Inside u (A.c i).source) :
    Integrable (fun s => u s * A.divIn P i s + A.act P i u s) σ ∧
    (∫ s, u s * A.divIn P i s + A.act P i u s ∂σ) = 0 := by
  classical
  obtain ⟨K,hK,hsub,hoff⟩ := hl
  let e := A.c i
  let L := fun s => u s * A.divIn P i s + A.act P i u s
  have loff : Off K L := by
    intro s hs
    have hg := offGerm hK hoff hs
    simp only [L,hoff s hs,A.actZero P i hg,zero_mul,zero_add]
  have lc : Continuous L := compactContinuous hK loff fun s hs =>
    ((A.continuous_scalar hu).continuousAt.mul (A.divContinuous hp i s (hsub hs))).add
      (A.actContinuous hp i hu s (hsub hs))
  refine ⟨lc.integrable_of_hasCompactSupport (compactSupport hK loff),?_⟩
  change (∫ s, L s ∂σ) = 0
  rw [A.integrate i L lc ⟨K,hK,hsub,loff⟩]
  let B := e '' K
  have hb : IsCompact B := hK.image_of_continuousOn (e.continuousOn.mono hsub)
  have bt : B ⊆ e.target := by
    rintro _ ⟨s,hs,rfl⟩
    exact e.map_source (hsub hs)
  let w := fun a : Fin d => e.target.indicator (fun z => A.pull i u z * P i a z)
  have wo (a : Fin d) : Off B (w a) := by
    intro z hz
    by_cases ht : z ∈ e.target
    · have hn : e.symm z ∉ K := fun h => hz ⟨e.symm z,h,e.right_inv ht⟩
      have hu0 : A.pull i u z = 0 := hoff (e.symm z) hn
      simp only [w,Set.indicator_of_mem ht,hu0,zero_mul]
    · simp [w,Set.indicator,ht]
  have we (a : Fin d) (z : Rn d) (hz : z ∈ e.target) :
      w a =ᶠ[𝓝 z] (fun y => A.pull i u y * P i a y) := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy (fun y : Rn d => A.pull i u y * P i a y)
  have wc (a : Fin d) (z : Rn d) : ContDiffAt ℝ ∞ (w a) z := by
    by_cases hz : z ∈ e.target
    · exact germSmooth ((hu i z hz).mul (hp i a z hz)) (we a z hz)
    · exact germSmooth contDiffAt_const (offGerm hb (wo a) (fun h => hz (bt h)))
  have wd (a : Fin d) (z : Rn d) (hz : z ∈ e.target) :
      fderiv ℝ (w a) z (axis a) =
        fderiv ℝ (A.pull i u) z (axis a) * P i a z +
          A.pull i u z * fderiv ℝ (P i a) z (axis a) := by
    rw [(we a z hz).fderiv_eq]
    exact dirMul ((hu i z hz).differentiableAt (by simp))
      ((hp i a z hz).differentiableAt (by simp)) _
  have he : e.target.indicator (fun z => A.rho i z * L (e.symm z)) =
      fun z => ∑ a, fderiv ℝ (w a) z (axis a) := by
    funext z
    by_cases hz : z ∈ e.target
    · rw [Set.indicator_of_mem hz]
      have hs : e.symm z ∈ (A.c i).source := e.map_target hz
      have hez : A.c i (e.symm z) = z := e.right_inv hz
      have hr := (A.rho_pos i z hz).ne'
      simp only [L,divIn,divAt,act,Set.indicator_of_mem hs,rawAct,hez,
        fun a => wd a z hz,Finset.sum_add_distrib,← Finset.mul_sum]
      change A.rho i z * (A.pull i u z * ((A.rho i z)⁻¹ *
        ∑ a, fderiv ℝ (P i a) z (axis a)) + (A.rho i z)⁻¹ *
        ∑ a, fderiv ℝ (A.pull i u) z (axis a) * P i a z) = _
      field_simp
      <;> ring
    · have hn : z ∉ B := fun h => hz (bt h)
      have hzero : ∀ a, fderiv ℝ (w a) z (axis a) = 0 := fun a =>
        zeroDir (offGerm hb (wo a) hn) _
      simp [Set.indicator,hz,hzero]
  rw [he]
  exact integralSumZero (fun a z => fderiv ℝ (w a) z (axis a))
    (fun a => integral_directional hb (wo a) (wc a) (axis a))

variable [σ.IsOpenPosMeasure]

/-- The local divergences agree pointwise. Testing the difference by a
nonnegative bump avoids differentiating the coordinate Jacobian twice. -/
lemma div_agree (hp : A.SmoothCurrent P) (hcomp : A.Compatible P)
    (i j s : S) (hi : s ∈ (A.c i).source) (hj : s ∈ (A.c j).source) :
    A.divIn P i s = A.divIn P j s := by
  have deny (a b : S) (ha : s ∈ (A.c a).source) (hb : s ∈ (A.c b).source)
      (hlt : A.divIn P a s < A.divIn P b s) : False := by
    have hn : ∀ᶠ y in 𝓝 s, 0 < A.divIn P b y - A.divIn P a y :=
      ((A.divContinuous hp b s hb).sub (A.divContinuous hp a s ha)).tendsto.eventually
        (Ioi_mem_nhds (sub_pos.mpr hlt))
    let O := {y | y ∈ (A.c a).source ∧ y ∈ (A.c b).source ∧
      0 < A.divIn P b y - A.divIn P a y}
    have hO : O ∈ 𝓝 s := inter_mem ((A.c a).open_source.mem_nhds ha)
      (inter_mem ((A.c b).open_source.mem_nhds hb) hn)
    obtain ⟨u,hu,hpos,h1,K,hK,hsub,hoff⟩ := A.bump s hO
    have hia := A.localIBP hp a u hu ⟨K,hK,fun _ h => (hsub h).1,hoff⟩
    have hib := A.localIBP hp b u hu ⟨K,hK,fun _ h => (hsub h).2.1,hoff⟩
    let w := fun y => u y * (A.divIn P b y - A.divIn P a y)
    have he : w = fun y => (u y * A.divIn P b y + A.act P b u y) -
        (u y * A.divIn P a y + A.act P a u y) := by
      funext y
      have hact : A.act P b u y = A.act P a u y := by
        by_cases hy : y ∈ K
        · exact hcomp b a y (hsub hy).2.1 (hsub hy).1 u hu
        · rw [A.actZero P b (offGerm hK hoff hy),A.actZero P a (offGerm hK hoff hy)]
      dsimp [w]
      rw [hact]
      ring
    have wi : Integrable w σ := by rw [he]; exact hib.1.sub hia.1
    have wz : (∫ y, w y ∂σ) = 0 := by
      rw [he,integral_sub hib.1 hia.1,hib.2,hia.2,sub_self]
    have wo : Off K w := fun y hy => by simp only [w,hoff y hy,zero_mul]
    have wc : Continuous w := compactContinuous hK wo fun y hy =>
      (A.continuous_scalar hu).continuousAt.mul
        ((A.divContinuous hp b y (hsub hy).2.1).sub (A.divContinuous hp a y (hsub hy).1))
    have wp : 0 ≤ w := by
      intro y
      by_cases hy : y ∈ K
      · exact mul_nonneg (hpos y) (hsub hy).2.2.le
      · exact le_of_eq (wo y hy).symm
    have wae : w =ᵐ[σ] 0 := (integral_eq_zero_iff_of_nonneg wp wi).mp wz
    have hm : σ {y | w y ≠ 0} = 0 := ae_iff.mp wae
    have ho : IsOpen {y | w y ≠ 0} := (isClosed_eq wc continuous_const).isOpen_compl
    have hws : 0 < w s := by
      dsimp [w]
      rw [h1.eq_of_nhds,one_mul]
      exact sub_pos.mpr hlt
    exact (ho.measure_pos σ ⟨s,hws.ne'⟩).ne' hm
  exact le_antisymm (le_of_not_gt (deny j i hj hi)) (le_of_not_gt (deny i j hi hj))

/-- The compactly supported divergence theorem for a vector density. -/
theorem integral_divergence (hp : A.SmoothCurrent P) (hcomp : A.Compatible P)
    {K : Set S} (hk : IsCompact K)
    (hoff : ∀ i z, z ∈ (A.c i).target → (A.c i).symm z ∉ K → ∀ a, P i a z = 0) :
    Continuous (A.divergence P) ∧ Off K (A.divergence P) ∧
      (∫ s, A.divergence P s ∂σ) = 0 := by
  have eq (i s : S) (hs : s ∈ (A.c i).source) :
      A.divergence P s = A.divIn P i s := A.div_agree hp hcomp s i s (A.center s) hs
  have dc : Continuous (A.divergence P) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply germContinuous (A.divContinuous hp s s (A.center s))
    filter_upwards [(A.c s).open_source.mem_nhds (A.center s)] with y hy
    exact (eq s y hy).symm
  have dz : Off K (A.divergence P) := by
    intro s hs
    have hc := A.center s
    have hn : ∀ᶠ y in 𝓝 s, y ∉ K := hk.isClosed.isOpen_compl.mem_nhds hs
    have he (a : Fin d) : P s a =ᶠ[𝓝 (A.c s s)] fun _ => 0 := by
      filter_upwards [(A.c s).open_target.mem_nhds ((A.c s).map_source hc),
        A.pullNear hc hn] with z hz hnot
      exact hoff s z hz hnot a
    have hd (a : Fin d) := zeroDir (he a) (axis a)
    simp only [divergence,divIn,divAt,hd,Finset.sum_const_zero,mul_zero]
  refine ⟨dc,dz,?_⟩
  let R := fun (u : S → ℝ) s => u s * A.divergence P s + A.act P s u s
  have rc (u : S → ℝ) (hu : A.Smooth u) : Continuous (R u) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have ha : ContinuousAt (fun y => A.act P y u y) s := by
      apply germContinuous (A.actContinuous hp s hu s (A.center s))
      filter_upwards [(A.c s).open_source.mem_nhds (A.center s)] with y hy
      exact hcomp s y y hy (A.center y) u hu
    exact ((A.continuous_scalar hu).continuousAt.mul dc.continuousAt).add ha
  have rs (u : S → ℝ) : Off K (R u) := by
    intro s hs
    have h := A.center s
    have hz := (A.c s).map_source h
    have hn : (A.c s).symm (A.c s s) ∉ K := by rwa [(A.c s).left_inv h]
    simp only [R,dz s hs,mul_zero,zero_add,act,Set.indicator_of_mem h,rawAct,
      hoff s _ hz hn,Finset.sum_const_zero]
  have rg (u : S → ℝ) (s : S) (h : u =ᶠ[𝓝 s] (fun _ => 0)) : R u s = 0 := by
    simp only [R,h.eq_of_nhds,A.actZero P s h,zero_mul,zero_add]
  have ra (u v : S → ℝ) (hu : A.Smooth u) (hv : A.Smooth v) :
      R (fun y => u y + v y) = fun y => R u y + R v y := by
    funext s
    have hs := A.center s
    have hz := (A.c s).map_source hs
    have hh : fderiv ℝ (A.pull s (fun y => u y + v y)) (A.c s s) =
        fderiv ℝ (A.pull s u) (A.c s s) + fderiv ℝ (A.pull s v) (A.c s s) :=
      (((hu s _ hz).differentiableAt (by simp)).hasFDerivAt.add
        ((hv s _ hz).differentiableAt (by simp)).hasFDerivAt).fderiv
    simp only [R,act,Set.indicator_of_mem hs,rawAct,hh,ContinuousLinearMap.add_apply,
      add_mul,Finset.sum_add_distrib,mul_add]
    ring
  have rl (i : S) (u : S → ℝ) (hu : A.Smooth u) (hl : Inside u (A.c i).source) :
      (∫ s, R u s ∂σ) = 0 := by
    have h := (A.localIBP hp i u hu hl).2
    obtain ⟨B,hB,hsub,ho⟩ := hl
    have he : R u = fun s => u s * A.divIn P i s + A.act P i u s := by
      funext s
      by_cases hs : s ∈ B
      · dsimp [R]
        rw [eq i s (hsub hs),hcomp s i s (A.center s) (hsub hs) u hu]
      · have hg := offGerm hB ho hs
        rw [rg u s hg,ho s hs,A.actZero P i hg,zero_mul,zero_add]
    rwa [he]
  have h := A.patchIntegral R hk rc rs rg ra rl
  have he : R (fun _ => 1) = A.divergence P := by
    funext s
    have hconst (a : Fin d) :
        fderiv ℝ (A.pull s (fun _ => 1)) (A.c s s) (axis a) = 0 := by
      change fderiv ℝ (fun _ : Rn d => (1 : ℝ)) (A.c s s) (axis a) = 0
      simp
    simp only [R,one_mul,act,Set.indicator_of_mem (A.center s),rawAct,hconst,
      zero_mul,Finset.sum_const_zero,mul_zero,add_zero]
  rwa [he] at h

end MetricAtlas
end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
end
