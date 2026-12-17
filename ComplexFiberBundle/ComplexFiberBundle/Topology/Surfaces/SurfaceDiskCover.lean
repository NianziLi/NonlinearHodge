import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Set Filter Metric
open scoped Topology

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

/-- On the critical set, an analytic real function is locally constant.
A zero of its derivative is either isolated or has an interval of zeros. -/
private theorem criticalValues_local {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U) {x : ℝ} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, deriv f y = 0 → f y = f x := by
  rcases (hf x hx).deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hi
  · obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hz)
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    intro _
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
      (hf.differentiableOn.mono (fun _ h => (hr' h).1)) (fun _ h => (hr' h).2)
      hy (mem_ball_self hr)
  · filter_upwards [eventually_nhdsWithin_iff.mp hi] with y hy
    intro h
    exact congrArg f (by_contra fun hn => hy hn h)

/-- A countable dense subset of the critical set realizes every critical value. -/
theorem criticalValues_countable {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U) :
    (f '' {x ∈ U | deriv f x = 0}).Countable := by
  let C := {x ∈ U | deriv f x = 0}
  obtain ⟨D,hD,hden⟩ := TopologicalSpace.exists_countable_dense ↥C
  refine (hD.image (fun x : C => f x)).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  let x' : C := ⟨x,hx⟩
  have h : {y : C | f y = f x} ∈ 𝓝 x' := by
    have hc : ContinuousAt (fun y : C => (y : ℝ)) x' := continuous_subtype_val.continuousAt
    filter_upwards [hc.eventually (criticalValues_local hU hf hx.1)] with y hy
    exact hy y.property.2
  obtain ⟨y,hy,he⟩ := hden.inter_nhds_nonempty h
  exact ⟨y,hy,he⟩

/-- Compact subsets of a regular level are finite. No differentiability
away from the subset is required. -/
theorem regularFiber_finite {f : ℝ → ℝ} {C : Set ℝ} {a : ℝ}
    (hC : IsCompact C) (h : ∀ x ∈ C, f x = a) (hd : ∀ x ∈ C, deriv f x ≠ 0) :
    C.Finite := by
  refine hC.finite (isDiscrete_iff_nhdsNE.mpr ?_)
  intro x hx
  rw [Filter.inf_principal_eq_bot]
  have hf := (differentiableAt_of_deriv_ne_zero (hd x hx)).hasDerivAt
  filter_upwards [hf.eventually_ne (c := a) (hd x hx)] with y hy
  exact fun h' => hy (h y h')

end ComplexFiberBundle.Topology.Surfaces.DiskCuts


noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A preferred complex coordinate disk with positive radius whose
closed round disk is contained in the target of the chart. -/
structure Disk (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] where
  center : S
  r : ℝ
  pos : 0 < r
  fits : closedBall (chartAt ℂ center center) r ⊆ (chartAt ℂ center).target

def level (x y : S) : ℝ := Complex.normSq (chartAt ℂ x y - chartAt ℂ x x)

namespace Disk
variable (A : Disk S)

abbrev coord := chartAt ℂ A.center
abbrev c := A.coord A.center
def core : Set S := A.coord.source ∩ A.coord ⁻¹' ball A.c A.r
def carrier : Set S := A.coord.source ∩ A.coord ⁻¹' closedBall A.c A.r
def rim : Set S := A.coord.source ∩ A.coord ⁻¹' sphere A.c A.r

lemma core_open : IsOpen A.core := A.coord.isOpen_inter_preimage isOpen_ball

lemma core_sub : A.core ⊆ A.carrier := fun _ h => ⟨h.1,ball_subset_closedBall h.2⟩

lemma rim_sub : A.rim ⊆ A.carrier := fun _ h => ⟨h.1,sphere_subset_closedBall h.2⟩

lemma core_center : A.center ∈ A.core := ⟨mem_chart_source _ _,mem_ball_self (x := A.c) A.pos⟩

lemma carrier_compact : IsCompact A.carrier := by
  have he : A.carrier = A.coord.symm '' closedBall A.c A.r := by
    ext x
    exact ⟨fun h => ⟨_,h.2,A.coord.left_inv h.1⟩,by
      rintro ⟨z,hz,rfl⟩
      exact ⟨A.coord.map_target (A.fits hz),by
        change A.coord (A.coord.symm z) ∈ closedBall A.c A.r
        rwa [A.coord.right_inv (A.fits hz)]⟩⟩
  rw [he]
  exact (isCompact_closedBall _ _).image_of_continuousOn (A.coord.continuousOn_symm.mono A.fits)

lemma rim_level {x : S} (hx : x ∈ A.rim) : level A.center x = A.r ^ 2 := by
  have h : dist (A.coord x) A.c = A.r := hx.2
  rw [level,Complex.normSq_eq_norm_sq,← dist_eq_norm,h]

def edge (t : ℝ) : S := A.coord.symm (circleMap A.c A.r t)

lemma edge_target (t : ℝ) : circleMap A.c A.r t ∈ A.coord.target :=
  A.fits (circleMap_mem_closedBall _ A.pos.le _)

lemma edge_coord (t : ℝ) : A.coord (A.edge t) = circleMap A.c A.r t :=
  A.coord.right_inv (A.edge_target t)

lemma edge_mem (t : ℝ) : A.edge t ∈ A.rim := by
  refine ⟨A.coord.map_target (A.edge_target t),?_⟩
  change A.coord (A.edge t) ∈ sphere A.c A.r
  rw [edge_coord]
  exact circleMap_mem_sphere _ A.pos.le _

lemma edge_continuous : Continuous A.edge := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (A.coord.continuousAt_symm (A.edge_target t)).comp (continuous_circleMap _ _).continuousAt

lemma rim_image : A.rim = A.edge '' Icc (-Real.pi) Real.pi := by
  ext x
  constructor
  · intro h
    have hd : ‖A.coord x - A.c‖ = A.r := by rw [← dist_eq_norm]; exact h.2
    refine ⟨(A.coord x - A.c).arg,⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,?_⟩
    have hz : circleMap A.c A.r (A.coord x - A.c).arg = A.coord x := by
      apply sub_left_injective (b := A.c)
      dsimp only
      rw [circleMap_sub_center,← hd,circleMap_zero_norm_arg]
    exact (congrArg A.coord.symm hz).trans (A.coord.left_inv h.1)
  · rintro ⟨t,_,rfl⟩
    exact A.edge_mem t

lemma rim_compact : IsCompact A.rim := by
  rw [A.rim_image]
  exact isCompact_Icc.image A.edge_continuous

end Disk

lemma analytic_circle (c : ℂ) (r t : ℝ) : AnalyticAt ℝ (circleMap c r) t := by
  have h : AnalyticAt ℂ (fun z : ℂ => c + r * Complex.exp (z * Complex.I)) ↑t :=
    analyticAt_const.add (analyticAt_const.mul
      (analyticAt_id.mul analyticAt_const).cexp)
  have h' : AnalyticAt ℝ (fun z : ℂ => c + r * Complex.exp (z * Complex.I)) ↑t :=
    h.restrictScalars
  exact h'.comp (Complex.ofRealCLM.analyticAt t)

variable [IsManifold 𝓘(ℂ,ℂ) ⊤ S]

lemma edge_transition (A : Disk S) (x : S) {t : ℝ} (ht : A.edge t ∈ (chartAt ℂ x).source) :
    AnalyticAt ℝ (chartAt ℂ x ∘ A.edge) t := by
  change A.coord.symm (circleMap A.c A.r t) ∈ (chartAt ℂ x).source at ht
  have h : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ⊤ ((chartAt ℂ x) ∘ A.coord.symm)
      (circleMap A.c A.r t) :=
    ((contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (n := ⊤) (x := x)).contMDiffAt
      ((chartAt ℂ x).open_source.mem_nhds ht)).comp _
        ((contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ⊤) (x := A.center)).contMDiffAt
          (A.coord.open_target.mem_nhds (A.edge_target t)))
  have e : AnalyticAt ℝ ((chartAt ℂ x) ∘ A.coord.symm) (circleMap A.c A.r t) :=
    (contMDiffAt_iff_contDiffAt.mp h).analyticAt.restrictScalars
  exact e.comp (analytic_circle _ _ _)

lemma edge_level (A : Disk S) (x : S) :
    AnalyticOnNhd ℝ (level x ∘ A.edge) (A.edge ⁻¹' (chartAt ℂ x).source) := by
  intro t ht
  have e := (edge_transition A x ht).sub (analyticAt_const (v := chartAt ℂ x x))
  have a := (Complex.reCLM.analyticAt _).comp e
  have b := (Complex.imCLM.analyticAt _).comp e
  unfold level
  simp only [Function.comp_def,Complex.normSq_apply]
  exact (a.mul a).add (b.mul b)

/-- Along every crossing of A's boundary, the signed defining function
for B's boundary has nonzero derivative. -/
def Crosses (A B : Disk S) : Prop :=
  ∀ t : ℝ, A.edge t ∈ B.rim → deriv (level B.center ∘ A.edge) t ≠ 0

omit [IsManifold 𝓘(ℂ,ℂ) ⊤ S] in
lemma Crosses.finite [T2Space S] {A B : Disk S} (h : Crosses A B) :
    (A.rim ∩ B.rim).Finite := by
  let C := Icc (-Real.pi) Real.pi ∩ A.edge ⁻¹' B.rim
  have hc : IsCompact C := isCompact_Icc.inter_right
    (B.rim_compact.isClosed.preimage A.edge_continuous)
  have hf : C.Finite := regularFiber_finite (f := level B.center ∘ A.edge) (a := B.r^2)
    hc (fun t ht => B.rim_level ht.2) (fun t ht => h t ht.2)
  refine (hf.image A.edge).subset ?_
  rintro x ⟨ha,hb⟩
  rw [A.rim_image] at ha
  obtain ⟨t,ht,rfl⟩ := ha
  exact ⟨t,⟨ht,hb⟩,rfl⟩

structure General (F : Set (Disk S)) : Prop where
  finite : F.Finite
  transverse : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Crosses A B ∨ Crosses B A
  double : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → B ≠ C → C ≠ A →
    ∀ x ∈ A.rim, x ∈ B.rim → x ∉ C.rim

def nodes (F : Set (Disk S)) : Set S :=
  {x | ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ x ∈ A.rim ∧ x ∈ B.rim}

omit [IsManifold 𝓘(ℂ,ℂ) ⊤ S] in
lemma General.nodes_finite [T2Space S] {F : Set (Disk S)} (h : General F) : (nodes F).Finite := by
  let P (A B : Disk S) := {x | A ≠ B ∧ x ∈ A.rim ∧ x ∈ B.rim}
  have hc (A) (hA : A ∈ F) (B) (hB : B ∈ F) : (P A B).Finite := by
    by_cases he : A = B
    · simp [P,he]
    rcases h.transverse A hA B hB he with e|e
    · exact e.finite.subset fun _ hx => hx.2
    · exact e.finite.subset fun _ hx => ⟨hx.2.2,hx.2.1⟩
  refine (h.finite.biUnion (t := fun A => ⋃ B ∈ F, P A B)
    (fun A hA => h.finite.biUnion (hc A hA))).subset ?_
  rintro x ⟨A,hA,B,hB,hx⟩
  exact mem_biUnion hA (mem_biUnion hB hx)

omit [IsManifold 𝓘(ℂ,ℂ) ⊤ S] in
lemma General.insert {F : Set (Disk S)} (h : General F) (A : Disk S)
    (hc : ∀ B ∈ F, Crosses B A) (hn : Disjoint A.rim (nodes F)) :
    General (insert A F) := by
  refine ⟨h.finite.insert A,?_,?_⟩
  · rintro B (rfl|hb) C (rfl|hc') hn'
    · exact absurd rfl hn'
    · exact Or.inr (hc C hc')
    · exact Or.inl (hc B hb)
    · exact h.transverse B hb C hc' hn'
  · rintro B hB C hC D hD bc cd db x hxb hxc hxd
    rcases hB with rfl|hb
    · exact disjoint_left.mp hn hxb ⟨C,hC.resolve_left bc.symm,D,hD.resolve_left db,cd,hxc,hxd⟩
    rcases hC with rfl|hc'
    · exact disjoint_left.mp hn hxc ⟨B,hb,D,hD.resolve_left cd.symm,db.symm,hxb,hxd⟩
    rcases hD with rfl|hd
    · exact disjoint_left.mp hn hxd ⟨B,hb,C,hc',bc,hxb,hxc⟩
    exact h.double B hb C hc' D hd bc cd db x hxb hxc hxd

/-- The levels giving tangencies to one previously chosen rim. -/
def forbidden (x : S) (A : Disk S) : Set ℝ :=
  let g := level x ∘ A.edge
  g '' {t ∈ A.edge ⁻¹' (chartAt ℂ x).source | deriv g t = 0}

lemma forbidden_countable (x : S) (A : Disk S) : (forbidden x A).Countable :=
  criticalValues_countable ((chartAt ℂ x).open_source.preimage A.edge_continuous)
    (edge_level A x)

variable [T2Space S]

/-- A disk around x can be inserted without tangencies or triple points.
The new disk still contains the core of prescribed radius r/2. -/
theorem insert_disk {F : Set (Disk S)} (h : General F) (x : S) {r : ℝ} (hr : 0 < r)
    (hr' : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    ∃ A : Disk S, General (insert A F) ∧ A.center = x ∧
      r/2 < A.r ∧ A.r < r := by
  let C := (level x '' nodes F) ∪ ⋃ B ∈ F, forbidden x B
  have hC : C.Countable := (h.nodes_finite.image (level x)).countable.union
    (h.finite.countable.biUnion (fun B _ => forbidden_countable x B))
  have hI : ((r/2)^2 : ℝ) < r^2 := by nlinarith
  obtain ⟨q,⟨ha,hb⟩,hq⟩ := (hC.dense_compl ℝ).inter_open_nonempty
    (Ioo ((r/2)^2) (r^2)) isOpen_Ioo (nonempty_Ioo.mpr hI)
  have he : (Real.sqrt q)^2 = q := Real.sq_sqrt ((sq_nonneg _).trans ha.le)
  have hl : r/2 < Real.sqrt q := by nlinarith [Real.sqrt_nonneg q]
  have hu : Real.sqrt q < r := by nlinarith [Real.sqrt_nonneg q]
  let A : Disk S := ⟨x,Real.sqrt q,by linarith,(closedBall_subset_closedBall hu.le).trans hr'⟩
  have eq {z : S} (hz : z ∈ A.rim) : level x z = q := (A.rim_level hz).trans he
  refine ⟨A,h.insert A ?_ ?_,rfl,hl,hu⟩
  · intro B hB t ht hzero
    exact hq (Or.inr (mem_biUnion hB (show q ∈ forbidden x B from
      ⟨t,⟨ht.1,hzero⟩,eq ht⟩)))
  · exact disjoint_left.mpr fun z hz hz' => hq (Or.inl ⟨z,hz',eq hz⟩)

theorem extend_finitely (r : S → ℝ) (hr : ∀ x, 0 < r x)
    (hr' : ∀ x, closedBall (chartAt ℂ x x) (r x) ⊆ (chartAt ℂ x).target)
    (I : Finset S) :
    ∃ F : Set (Disk S), General F ∧
      ∀ x ∈ I, ∃ A ∈ F, A.center = x ∧ r x / 2 < A.r ∧ A.r < r x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨∅,⟨finite_empty,by simp,by simp⟩,by simp⟩
  | @insert x I _ ih =>
    obtain ⟨F,hF,hI⟩ := ih
    obtain ⟨A,hg,he,hlo,hhi⟩ := insert_disk hF x (hr x) (hr' x)
    refine ⟨insert A F,hg,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact ⟨A,mem_insert _ _,he,hlo,hhi⟩
    obtain ⟨B,hB,hB'⟩ := hI y h
    exact ⟨B,mem_insert_of_mem _ hB,hB'⟩

/-- Every compact Riemann surface admits a finite cover by the open
cores of embedded coordinate disks, with pairwise transverse boundaries
and no triple intersection of boundaries. -/
theorem finiteDiskCover [CompactSpace S] :
    ∃ F : Set (Disk S), General F ∧ (∀ x : S, ∃ A ∈ F, x ∈ A.core) ∧
      (nodes F).Finite := by
  have h (x : S) : ∃ r : ℝ, 0 < r ∧ closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target :=
    nhds_basis_closedBall.mem_iff.mp ((chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
  choose r hr hfit using h
  let U (x : S) := (chartAt ℂ x).source ∩ (chartAt ℂ x) ⁻¹' ball (chartAt ℂ x x) (r x / 2)
  have ho (x : S) : IsOpen (U x) := (chartAt ℂ x).isOpen_inter_preimage isOpen_ball
  have hc : univ ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_chart_source _ _,
      mem_ball_self (x := chartAt ℂ x x) (half_pos (hr x))⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U ho hc
  obtain ⟨F,hF,hcov⟩ := extend_finitely r hr hfit I
  refine ⟨F,hF,?_,hF.nodes_finite⟩
  intro x
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hI (mem_univ x))
  obtain ⟨A,hA,rfl,hlt,_⟩ := hcov y hy
  refine ⟨A,hA,hx.1,?_⟩
  exact (ball_subset_ball (x := A.c) hlt.le) (show A.coord x ∈ ball A.c (r A.center/2) from hx.2)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
