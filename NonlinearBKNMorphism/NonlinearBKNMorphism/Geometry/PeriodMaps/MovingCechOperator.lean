import NonlinearBKNMorphism.Geometry.PeriodMaps.LinearCompactFamilies
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set
open scoped ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

abbrev Unknown (ι B : Type) := (ι → DiskAlgebra) × B

/-- Finite compact pieces of moving overlaps. The source coordinates cover
the entire closed disk of each chart. The target coordinates lie in the
open unit disks. Rows may repeat the same ordered pair of charts. -/
structure Rows (E B ι J : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Fintype ι] where
  K : J → Set ℂ
  compact : ∀ j, IsCompact (K j)
  left : J → ι
  right : J → ι
  sub : ∀ j, K j ⊆ Disk
  cover : ∀ (i : ι) (z : ℂ), ‖z‖ ≤ 1 → ∃ j, left j = i ∧ z ∈ K j
  w : J → E → ℂ → ℂ
  M : J → E → ℂ → B →L[ℂ] ℂ
  normal : Unknown ι B →L[ℂ] ℂ

namespace Rows
variable {E B ι J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] [Fintype J]
  (P : Rows E B ι J)

instance compactK (j : J) : CompactSpace ↥(P.K j) := isCompact_iff_compactSpace.mp (P.compact j)

abbrev Obs := ∀ j, C(↥(P.K j),ℂ)
abbrev CoordData := P.Obs × ℂ

/-- The coordinate changes and the finite system of cocycles need
only be holomorphic on neighborhoods of the compact pieces. -/
structure Regular (s : E) : Prop where
  vertical : ∀ j z, z ∈ P.K j → ‖P.w j s z‖ < 1
  chart : ∀ j z, z ∈ P.K j → ∀ᶠ p in 𝓝 (s,z),
    DifferentiableAt ℂ (Function.uncurry (P.w j)) p
  matrix : ∀ j z, z ∈ P.K j → ∀ᶠ p in 𝓝 (s,z),
    DifferentiableAt ℂ (Function.uncurry (P.M j)) p

def coord (i : ι) : Unknown ι B →L[ℂ] DiskAlgebra :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ _)

def base : Unknown ι B →L[ℂ] B := ContinuousLinearMap.snd ℂ _ _

def restrictDisk (j : J) : DiskAlgebra →L[ℂ] C(↥(P.K j),ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ (⟨fun z => ⟨z.val,P.sub j z.property⟩,
    continuous_subtype_val.subtype_mk _⟩ : C(↥(P.K j),↥Disk))).comp diskSpace.subtypeL

omit [Fintype J] [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem restrict_apply (j : J) (u : DiskAlgebra) (z : ↥(P.K j)) :
    P.restrictDisk j u z = eval z.val u := (eval_mem (P.sub j z.property) u).symm

def evalRow (j : J) (t : E) : DiskAlgebra →L[ℂ] C(↥(P.K j),ℂ) :=
  applyFamily (compactFamily (fun s z => eval (P.w j s z)) (P.K j) t)

def coeffRow (j : J) (t : E) : B →L[ℂ] C(↥(P.K j),ℂ) :=
  applyFamily (compactFamily (P.M j) (P.K j) t)

def lowerRow (j : J) (t : E) : Unknown ι B →L[ℂ] C(↥(P.K j),ℂ) :=
  (P.evalRow j t).comp (coord (P.right j)) + (P.coeffRow j t).comp base

def leftRows : Unknown ι B →L[ℂ] P.Obs :=
  ContinuousLinearMap.pi fun j => (P.restrictDisk j).comp (coord (P.left j))

def lowerRows (t : E) : Unknown ι B →L[ℂ] P.Obs :=
  ContinuousLinearMap.pi fun j => P.lowerRow j t

def operator (t : E) : Unknown ι B →L[ℂ] P.CoordData :=
  (P.leftRows - P.lowerRows t).prod P.normal

variable {P} {s : E}

omit [Fintype J] in
theorem Regular.eval_holomorphic (h : P.Regular s) (j : J) :
    ∀ z ∈ P.K j, ∀ᶠ p in 𝓝 (s,z), DifferentiableAt ℂ
      (Function.uncurry (fun t z => eval (P.w j t z))) p := by
  intro z hz
  have h₁ := h.chart j z hz
  have h₂ := h₁.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (h.vertical j z hz))
  filter_upwards [h₁,h₂] with p hp hv
  exact (eval_hol hv).comp p hp

omit [Fintype J] in
theorem Regular.eval_compact (h : P.Regular s) (j : J) :
    IsCompactOperator (P.evalRow j s) := by
  have h₁ := (compactFamily_eventually (h.chart j)).self_of_nhds
  have h₂ := (compactFamily_eventually (E := E) (V := DiskAlgebra →L[ℂ] ℂ) (F := ℂ)
        (f := fun t z => eval (P.w j t z)) (h.eval_holomorphic j)).self_of_nhds
  refine compact_eval (compactFamily (P.w j) (P.K j) s) ?_ _ ?_
  · intro z
    rw [h₁]
    exact h.vertical j z.val z.property
  · intro u z
    rw [evalRow,applyFamily_eval,h₂,h₁]

variable [FiniteDimensional ℂ B]

theorem Regular.lower_compact (h : P.Regular s) :
    IsCompactOperator (P.lowerRows s) := by
  let _ : ProperSpace B := FiniteDimensional.proper ℂ B
  apply compact_pi
  intro j
  have hc : IsCompactOperator (P.coeffRow j s) :=
    (isCompactOperator_id (E := B)).clm_comp (P.coeffRow j s)
  exact ((h.eval_compact j).comp_clm (coord (P.right j))).add (hc.comp_clm base)

variable [FiniteDimensional ℂ E]

omit [Fintype J] [FiniteDimensional ℂ B] in
theorem Regular.lower_diff (h : P.Regular s) (j : J) :
    DifferentiableAt ℂ (P.lowerRow j) s := by
  have h₁ : DifferentiableAt ℂ (P.evalRow j) s :=
    (applyFamily (X := DiskAlgebra) (Z := ℂ) (K := ↥(P.K j))).differentiableAt.comp s
      (differentiableAt_compactFamily (h.eval_holomorphic j)
        (compactFamily_eventually (E := E) (V := DiskAlgebra →L[ℂ] ℂ) (F := ℂ)
        (f := fun t z => eval (P.w j t z)) (h.eval_holomorphic j)))
  have h₂ : DifferentiableAt ℂ (P.coeffRow j) s :=
    (applyFamily (X := B) (Z := ℂ) (K := ↥(P.K j))).differentiableAt.comp s
      (differentiableAt_compactFamily (h.matrix j) (compactFamily_eventually (E := E) (V := B →L[ℂ] ℂ) (F := ℂ) (f := P.M j) (h.matrix j)))
  exact (h₁.clm_comp (differentiableAt_const (coord (B := B) (P.right j)))).add
    (h₂.clm_comp (differentiableAt_const (base (ι := ι) (B := B))))

omit [FiniteDimensional ℂ B] in
theorem Regular.operator_diff (h : P.Regular s) : DifferentiableAt ℂ P.operator s := by
  have h₁ : DifferentiableAt ℂ (P.lowerRows) s :=
    diff_pi (a := fun t j => P.lowerRow j t) (h.lower_diff)
  let A : P.Obs →L[ℂ] P.CoordData := ContinuousLinearMap.inl ℂ P.Obs ℂ
  let F : (Unknown ι B →L[ℂ] P.Obs) →L[ℂ] (Unknown ι B →L[ℂ] P.CoordData) :=
    ContinuousLinearMap.compL ℂ (Unknown ι B) P.Obs P.CoordData A
  let T := P.leftRows.prod P.normal
  have he : P.operator = fun t => T - F (P.lowerRows t) := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext rfl (sub_zero (P.normal x)).symm
  have hd : DifferentiableAt ℂ (fun t => F (P.lowerRows t)) s :=
    DifferentiableAt.comp (𝕜 := ℂ) (E := E) (F := Unknown ι B →L[ℂ] P.Obs)
      (G := Unknown ι B →L[ℂ] P.CoordData) (f := P.lowerRows) (g := ⇑F) s
      (ContinuousLinearMap.differentiableAt (E := Unknown ι B →L[ℂ] P.Obs)
        (F := Unknown ι B →L[ℂ] P.CoordData) F) h₁
  rw [he]
  exact @DifferentiableAt.const_sub ℂ _ E _ _ (Unknown ι B →L[ℂ] P.CoordData)
    _ _ (fun t => F (P.lowerRows t)) s hd T

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
/-- The sup norm of all local functions is controlled by the source
restrictions because these compact pieces cover every closed disk. -/
theorem left_estimate (P : Rows E B ι J) (x : Unknown ι B) :
    ‖x.1‖ ≤ ‖P.leftRows x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply norm_le (norm_nonneg _)
  intro z hz
  obtain ⟨j,rfl,h⟩ := P.cover i z hz
  rw [← P.restrict_apply j (x.1 (P.left j)) ⟨z,h⟩]
  exact ((P.leftRows x j).norm_coe_le_norm ⟨z,h⟩).trans (norm_le_pi_norm (P.leftRows x) j)

def correction (P : Rows E B ι J) (s : E) : Unknown ι B →L[ℂ] (P.Obs × B) :=
  (P.lowerRows s).prod base

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem correction_bound (P : Rows E B ι J) (s : E) (x : Unknown ι B) :
    ‖x‖ ≤ ‖P.operator s x‖ + ‖P.correction s x‖ := by
  change ‖x‖ ≤ ‖(P.leftRows x - P.lowerRows s x,P.normal x)‖ + ‖(P.lowerRows s x,x.2)‖
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def]
  apply max_le
  · exact (P.left_estimate x).trans ((norm_le_norm_sub_add _ _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
  exact le_add_of_nonneg_of_le (le_max_of_le_left (norm_nonneg _)) (le_max_right _ _)

omit [FiniteDimensional ℂ E] in
theorem Regular.compact_correction (h : P.Regular s) :
    IsCompactOperator (P.correction s) := by
  let _ : ProperSpace B := FiniteDimensional.proper ℂ B
  exact compact_prod _ _ h.lower_compact ((isCompactOperator_id (E := B)).comp_clm base)

def value (P : Rows E B ι J) (t : E) (x : Unknown ι B) (j : J) (z : ℂ) : ℂ :=
  eval z (x.1 (P.left j)) - (eval (P.w j t z) (x.1 (P.right j)) + P.M j t z x.2)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem Regular.operator_eq (h : P.Regular s) :
    ∀ᶠ t in 𝓝 s, ∀ j (z : ↥(P.K j)) (x : Unknown ι B),
      (P.operator t x).1 j z = P.value t x j z.val := by
  apply eventually_all.mpr
  intro j
  have h₁ := compactFamily_eventually (E := E) (V := DiskAlgebra →L[ℂ] ℂ) (F := ℂ)
    (f := fun t z => eval (P.w j t z)) (h.eval_holomorphic j)
  have h₂ := compactFamily_eventually (E := E) (V := B →L[ℂ] ℂ) (F := ℂ) (f := P.M j) (h.matrix j)
  filter_upwards [h₁,h₂] with t ht ht' z x
  change P.restrictDisk j (x.1 (P.left j)) z -
    (P.evalRow j t (x.1 (P.right j)) z + P.coeffRow j t x.2 z) = _
  rw [P.restrict_apply,evalRow,coeffRow,applyFamily_eval,applyFamily_eval,ht,ht']
  rfl

/-- Injectivity is tested only on solutions of the homogeneous system
at the central parameter, with the given scalar normalization. -/
def Rigid (P : Rows E B ι J) (s : E) : Prop :=
  ∀ x : Unknown ι B, P.normal x = 0 → (∀ j z, z ∈ P.K j → P.value s x j z = 0) → x = 0

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem Regular.injective (h : P.Regular s) (hr : P.Rigid s) :
    Function.Injective (P.operator s) := by
  intro x y he
  have hz : P.operator s (x-y) = 0 := by rw [map_sub,he,sub_self]
  apply sub_eq_zero.mp
  apply hr _ (congrArg Prod.snd hz)
  intro j z hK
  rw [← h.operator_eq.self_of_nhds j ⟨z,hK⟩,hz]
  rfl

variable (rhs : J → E → ℂ → ℂ)
def data (P : Rows E B ι J) (s : E) : P.CoordData :=
  (fun j => compactFamily (rhs j) (P.K j) s,0)

def Solves (P : Rows E B ι J) (t : E) (x : Unknown ι B) : Prop :=
  P.normal x = 0 ∧ ∀ j z, z ∈ P.K j → P.value t x j z = rhs j t z

def DataRegular (P : Rows E B ι J) (s : E) : Prop :=
  ∀ j z, z ∈ P.K j → ∀ᶠ p in 𝓝 (s,z), DifferentiableAt ℂ (Function.uncurry (rhs j)) p

omit [FiniteDimensional ℂ B] in
theorem data_diff (h : P.DataRegular rhs s) : DifferentiableAt ℂ (P.data rhs) s := by
  have hd : DifferentiableAt ℂ (fun t j => compactFamily (rhs j) (P.K j) t) s :=
    differentiableAt_pi.mpr fun j => differentiableAt_compactFamily (h j)
      (compactFamily_eventually (h j))
  exact hd.prodMk (differentiableAt_const _)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem solution_eventually (h : P.Regular s) (hg : P.DataRegular rhs s)
    {u : E → Unknown ι B} (hu : ∀ᶠ t in 𝓝 s, P.Solves rhs t (u t)) :
    ∀ᶠ t in 𝓝 s, P.operator t (u t) = P.data rhs t := by
  have hh : ∀ᶠ t in 𝓝 s, ∀ j (z : ↥(P.K j)),
      compactFamily (rhs j) (P.K j) t z = rhs j t z.val :=
    eventually_all.mpr fun j => compactFamily_eventually (hg j)
  filter_upwards [h.operator_eq,hh,hu] with t ht hr hs
  apply Prod.ext _ hs.1
  funext j
  apply ContinuousMap.ext
  intro z
  exact (ht j z _).trans ((hs.2 j z.val z.property).trans (hr j z).symm)

/-- A normalized scalar Čech system with a finite-dimensional correction.
The unknowns are the disk functions and the correction coefficients
together. The estimate is uniform for all nearby parameters. In particular
the central uniqueness assumption implies nearby uniqueness. -/
theorem movingCechEstimate (h : P.Regular s) (hr : P.Rigid s) (hg : P.DataRegular rhs s) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 s, ∀ x : Unknown ι B, ‖x‖ ≤ C * ‖P.operator t x‖) ∧
      ∀ u : E → Unknown ι B, (∀ᶠ t in 𝓝 s, P.Solves rhs t (u t)) →
        DifferentiableAt ℂ u s := by
  obtain ⟨hb,hd⟩ := stable_solution h.operator_diff (data_diff rhs hg) (P.correction s)
    h.compact_correction (P.correction_bound s) (h.injective hr)
  exact ⟨hb,fun _ hu => hd _ (solution_eventually rhs h hg hu)⟩

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem regular_near (h : P.Regular s) : ∀ᶠ t in 𝓝 s, P.Regular t := by
  have H : ∀ᶠ t in 𝓝 s, ∀ j z, z ∈ P.K j →
      ‖P.w j t z‖ < 1 ∧
      (∀ᶠ p in 𝓝 (t,z), DifferentiableAt ℂ (Function.uncurry (P.w j)) p) ∧
      (∀ᶠ p in 𝓝 (t,z), DifferentiableAt ℂ (Function.uncurry (P.M j)) p) := by
    apply eventually_all.mpr
    intro j
    apply (P.compact j).eventually_forall_of_forall_eventually
    intro z hz
    exact ((h.chart j z hz).self_of_nhds.continuousAt.norm.eventually
      (gt_mem_nhds (h.vertical j z hz))).and
      ((h.chart j z hz).eventually_nhds.and (h.matrix j z hz).eventually_nhds)
  exact H.mono fun _ ht =>
    ⟨fun j z hz => (ht j z hz).1,fun j z hz => (ht j z hz).2.1,
      fun j z hz => (ht j z hz).2.2⟩

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem data_near (hg : P.DataRegular rhs s) : ∀ᶠ t in 𝓝 s, P.DataRegular rhs t := by
  apply eventually_all.mpr
  intro j
  exact (P.compact j).eventually_forall_of_forall_eventually
    fun z hz => (hg j z hz).eventually_nhds

theorem rigid_near (h : P.Regular s) (hr : P.Rigid s) :
    ∀ᶠ t in 𝓝 s, P.Rigid t := by
  obtain ⟨C,hC,hb⟩ := compact_bound (P.operator s) (P.correction s)
    h.compact_correction (P.correction_bound s) (h.injective hr)
  filter_upwards [stable_bound h.operator_diff.continuousAt hC hb,h.operator_eq] with t ht he
  intro x hn hx
  have hz : P.operator t x = 0 := by
    apply Prod.ext _ hn
    funext j
    apply ContinuousMap.ext
    intro z
    exact (he j z x).trans (hx j z.val z.property)
  exact norm_le_zero_iff.mp (by simpa only [hz,norm_zero,mul_zero] using ht x)

/-- The correction coefficients and all interior values of the local
disk solutions are jointly holomorphic in their natural variables. -/
theorem analytic_solution (h : P.Regular s) (hr : P.Rigid s) (hg : P.DataRegular rhs s)
    {u : E → Unknown ι B} (hu : ∀ᶠ t in 𝓝 s, P.Solves rhs t (u t)) :
    AnalyticAt ℂ u s ∧ AnalyticAt ℂ (fun t => (u t).2) s ∧
      ∀ (i : ι) (z : ℂ), ‖z‖ < 1 →
        AnalyticAt ℂ (fun p : E × ℂ => eval p.2 ((u p.1).1 i)) (s,z) := by
  have hd : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ u t := by
    filter_upwards [regular_near h,rigid_near h hr,data_near rhs hg,hu.eventually_nhds]
      with t ht hr' hg' hu'
    exact (movingCechEstimate rhs ht hr' hg').2 u hu'
  obtain ⟨U,hU,ho,hs⟩ := eventually_nhds_iff.mp hd
  have ha : AnalyticAt ℂ u s := differentiableOn_analyticOnNhd ho
    (fun t ht => (hU t ht).differentiableWithinAt) s hs
  refine ⟨ha,?_,?_⟩
  · have hg : DifferentiableOn ℂ (fun t => (u t).2) U :=
      fun t ht => ((base (B := B) (ι := ι)).differentiableAt.comp t (hU t ht)).differentiableWithinAt
    exact differentiableOn_analyticOnNhd ho hg s hs
  intro i z hz
  have H : DifferentiableOn ℂ (fun p : E × ℂ => eval p.2 ((u p.1).1 i))
      (U ×ˢ Metric.ball 0 1) := by
    intro p hp
    have he : DifferentiableAt ℂ eval p.2 := eval_hol (by simpa [Metric.mem_ball] using hp.2)
    have hc : DifferentiableAt ℂ (fun q : E × ℂ => (u q.1).1 i) p :=
      (coord (B := B) i).differentiableAt.comp p ((hU p.1 hp.1).comp p differentiableAt_fst)
    exact ((he.comp p differentiableAt_snd).clm_apply hc).differentiableWithinAt
  exact differentiableOn_analyticOnNhd (ho.prod Metric.isOpen_ball) H (s,z)
    ⟨hs,by simpa [Metric.mem_ball] using hz⟩

end Rows

end ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
end
