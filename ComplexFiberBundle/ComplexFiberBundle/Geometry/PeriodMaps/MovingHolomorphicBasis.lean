import ComplexFiberBundle.Geometry.PeriodMaps.CurveCohomologyRank
import Mathlib.LinearAlgebra.Isomorphisms
import ComplexFiberBundle.Geometry.PeriodMaps.MovingCechOperator
import Mathlib.Geometry.Manifold.Complex
import ComplexFiberBundle.Geometry.PeriodMaps.RestrictHolomorphicClass

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod
namespace Cohomology

variable {n : ℕ}

namespace Equations
variable {X D ι I : Type} [TopologicalSpace X] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [ChartedSpace D X] {K : Cech.Coeff X ℂ} {U : Opens X}
  {A : ι → Set X} {p : Code K U} {r : ι → X → ℂ}

/-- Representatives by unrestricted local functions on a cover. -/
def Represents (p : Code K U) (A : ι → Set X) (r : ι → X → ℂ) : Prop :=
  ∀ i, ∀ x ∈ U, x ∈ A i → p.rep x - r i ∈ K x

/-- A splitting need only be specified on the patches. Neither the local
functions nor the solution is constrained outside the corresponding open. -/
def Splits (K : Cech.Coeff X ℂ) (U : Opens X) (A : ι → Set X) (r u : ι → X → ℂ) : Prop :=
  (∀ i, ∀ x ∈ U, x ∈ A i → u i ∈ K x) ∧
  ∀ i j, ∀ x ∈ U, x ∈ A i → x ∈ A j → u i x - u j x = r i x - r j x

def GermStable (K : Cech.Coeff X ℂ) : Prop :=
  ∀ x, ∀ u v : X → ℂ, u ∈ K x → u =ᶠ[𝓝 x] v → v ∈ K x

theorem ox_stable : GermStable (oxCoeff D X) := by
  intro x u v hu hv
  rw [oxCoeff_iff] at hu ⊢
  rwa [← Germ.coe_eq.mpr hv]

theorem patch_lifts (p : Code K U) (x : X) (hx : x ∈ U) :
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ ∃ r : X → ℂ, ∀ y ∈ A, p.rep y - r ∈ K y := by
  obtain ⟨r,hr⟩ := p.lift x hx
  obtain ⟨A,hA,ho,hx⟩ := mem_nhds_iff.mp hr
  exact ⟨A,ho,hx,r,hA⟩

theorem Represents.difference (h : Represents p A r) {x : X} (hx : x ∈ U)
    {i j : ι} (hi : x ∈ A i) (hj : x ∈ A j) : r i - r j ∈ K x := by
  have he := (K x).sub_mem (h j x hx hj) (h i x hx hi)
  rwa [sub_sub_sub_cancel_left] at he

theorem Represents.splits_of_null (h : Represents p A r)
    (hp : clQ (unrestricted K U 0) = clQ p) :
    ∃ u, Splits K U A r u := by
  obtain ⟨b,hb⟩ := (eq_classes _ _).mp hp
  refine ⟨fun i => r i - b,?_,?_⟩
  · intro i x hx hi
    have hx' : p.rep x - b ∈ K x := by
      have h₀ := hb x hx
      change p.rep x - (0 : X → ℂ) - b ∈ K x at h₀
      rwa [sub_zero] at h₀
    have hs := (K x).sub_mem hx' (h i x hx hi)
    rwa [sub_sub_sub_cancel_left] at hs
  · intro i j x _ _ _
    exact sub_sub_sub_cancel_right _ _ _

theorem Represents.null_of_splits (h : Represents p A r) (hs : GermStable K)
    (ho : ∀ i, IsOpen (A i)) (hc : ∀ x ∈ U, ∃ i, x ∈ A i)
    {u : ι → X → ℂ} (hu : Splits K U A r u) :
    clQ (unrestricted K U 0) = clQ p := by
  classical
  let b : X → ℂ := fun x => if hx : x ∈ U then
    r (hc x hx).choose x - u (hc x hx).choose x else 0
  refine (eq_classes _ _).mpr ⟨b,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  have he := (K x).add_mem (h i x hx hi) (hu.1 i x hx hi)
  change p.rep x - (0 : X → ℂ) - b ∈ K x
  rw [sub_zero]
  apply hs _ _ _ he
  filter_upwards [U.isOpen.eventually_mem hx, (ho i).eventually_mem hi] with y hy hy'
  have e := hu.2 i _ y hy hy' (hc y hy).choose_spec
  change y ∈ U at hy
  simp only [Pi.add_apply,Pi.sub_apply,b,dite_eq_left hy]
  have heq : r i y - u i y = r (hc y hy).choose y - u (hc y hy).choose y := by
    linear_combination -e
  rw [← heq]
  abel

theorem Represents.null_iff (h : Represents p A r) (hs : GermStable K)
    (ho : ∀ i, IsOpen (A i)) (hc : ∀ x ∈ U, ∃ i, x ∈ A i) :
    clQ (unrestricted K U 0) = clQ p ↔ ∃ u, Splits K U A r u := by
  exact ⟨h.splits_of_null,fun ⟨_,hu⟩ => h.null_of_splits hs ho hc hu⟩

/-- A simultaneous choice of local representatives for finitely many
classes and one right hand side. -/
theorem joint_lifts {I : Type} [Finite I] (p : Code K U) (q : I → Code K U)
    (x : X) (hx : x ∈ U) :
    ∃ W : Set X, W ∈ 𝓝 x ∧ W ⊆ U ∧ ∃ (a : X → ℂ) (b : I → X → ℂ),
      ∀ y ∈ W, p.rep y - a ∈ K y ∧ ∀ i, (q i).rep y - b i ∈ K y := by
  obtain ⟨a,ha⟩ := p.lift x hx
  choose b hb using fun i => (q i).lift x hx
  have hh := ha.and (eventually_all.mpr hb)
  exact ⟨{y | y ∈ U ∧ p.rep y - a ∈ K y ∧ ∀ i, (q i).rep y - b i ∈ K y},
    (U.isOpen.eventually_mem hx).and hh,fun _ h => h.1,a,b,fun _ h => h.2⟩

variable [Fintype I]

def mix (a : X → ℂ) (b : I → X → ℂ) (c : I → X → ℂ) : X → ℂ :=
  a + ∑ i, c i * b i

omit [TopologicalSpace X] in
theorem mix_apply (a : X → ℂ) (b : I → X → ℂ) (c : I → X → ℂ) (x : X) :
    mix a b c x = a x + ∑ i, c i x * b i x := by simp [mix,Finset.sum_apply]

omit [TopologicalSpace X] in
theorem mix_sub (a a' : X → ℂ) (b b' : I → X → ℂ) (c : I → X → ℂ) :
    mix a b c - mix a' b' c = mix (a - a') (fun i => b i - b' i) c := by
  simp only [mix,mul_sub,Finset.sum_sub_distrib]
  abel

theorem mix_mem {x : X} {a : X → ℂ} {b c : I → X → ℂ}
    (ha : a ∈ oxCoeff D X x) (hb : ∀ i, b i ∈ oxCoeff D X x)
    (hc : ∀ i, c i ∈ oxCoeff D X x) : mix a b c ∈ oxCoeff D X x := by
  refine (oxCoeff D X x).add_mem ha (AddSubgroup.sum_mem _ fun i _ => ?_)
  have h := hb i
  have h' := hc i
  change ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ _ y at h h' ⊢
  filter_upwards [h,h'] with y hy hy'
  exact hy'.mul hy

def mixCode (p : Code (oxCoeff D X) U) (q : I → Code (oxCoeff D X) U)
    (c : I → X → ℂ) (hc : ∀ x ∈ U, ∀ i, c i ∈ oxCoeff D X x) :
    Code (oxCoeff D X) U where
  rep x := mix (p.rep x) (fun i => (q i).rep x) c
  lift x hx := by
    obtain ⟨W,hW,hw,u,v,huv⟩ := joint_lifts p q x hx
    refine ⟨mix u v c,?_⟩
    filter_upwards [hW] with y hy
    rw [mix_sub]
    exact mix_mem (huv y hy).1 (huv y hy).2 (hc y (hw hy))

theorem Represents.mixCode {p : Code (oxCoeff D X) U} {q : I → Code (oxCoeff D X) U}
    {b : I → ι → X → ℂ} (hp : Represents p A r) (hq : ∀ i, Represents (q i) A (b i))
    (c : I → X → ℂ) (hc : ∀ x ∈ U, ∀ i, c i ∈ oxCoeff D X x) :
    Represents (Equations.mixCode p q c hc) A (fun j => mix (r j) (fun i => b i j) c) := by
  intro j x hx hx'
  simp only [Equations.mixCode,mix_sub]
  exact mix_mem (hp j x hx hx') (fun i => hq i j x hx hx') (hc x hx)

end Equations

end Cohomology

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end

noncomputable section
open Filter Topology Set
open scoped ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate.Rows
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {E B ι J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] [Fintype J]
  (P : Rows E B ι J)

/-- Constant shifts which leave every active Čech row unchanged. -/
def shifts : Submodule ℂ (ι → ℂ) where
  carrier := {a | ∀ j, (P.K j).Nonempty → a (P.left j) = a (P.right j)}
  zero_mem' _ _ := rfl
  add_mem' := fun ha hb j hj => congrArg₂ (· + ·) (ha j hj) (hb j hj)
  smul_mem' := fun c _ ha j hj => congrArg (c • ·) (ha j hj)

def shiftProj : (ι → ℂ) →L[ℂ] P.shifts :=
  (P.shifts.projectionOnto _ P.shifts.exists_isCompl.choose_spec).toContinuousLinearMap

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J] in
theorem shiftProj_fixed (a : P.shifts) : P.shiftProj a.val = a :=
  Submodule.projectionOnto_apply_left P.shifts.exists_isCompl.choose_spec a

def centers : Unknown ι B →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => (eval 0).comp (coord i)

def anchor : Unknown ι B →L[ℂ] P.shifts := P.shiftProj.comp centers

def augmented (t : E) : Unknown ι B →L[ℂ] P.CoordData × P.shifts :=
  (P.operator t).prod P.anchor

def ModuloConstants (s : E) : Prop :=
  ∀ x : Unknown ι B, (∀ j z, z ∈ P.K j → P.value s x j z = 0) →
    x.2 = 0 ∧ ∀ i z, ‖z‖ ≤ 1 → eval z (x.1 i) = eval 0 (x.1 i)

variable {P} {s : E}

theorem augmented_injective (h : P.Regular s) (hr : P.ModuloConstants s) :
    Function.Injective (P.augmented s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : ∀ j z, z ∈ P.K j → P.value s x j z = 0 := by
    intro j z hz
    rw [← h.operator_eq.self_of_nhds j ⟨z,hz⟩ x]
    exact congrArg (fun a : P.CoordData × P.shifts => a.1.1 j ⟨z,hz⟩) hx
  obtain ⟨hb,hu⟩ := hr x he
  have hc : centers x ∈ P.shifts := by
    rintro j ⟨z,hz⟩
    have hh := he j z hz
    change eval 0 (x.1 (P.left j)) = eval 0 (x.1 (P.right j))
    rw [value,hb,map_zero,add_zero,sub_eq_zero,
      hu (P.left j) z (by simpa [Disk,Metric.mem_closedBall] using P.sub j hz),
      hu (P.right j) (P.w j s z) (h.vertical j z hz).le] at hh
    exact hh
  have ha : P.shiftProj (centers x) = 0 := congrArg Prod.snd hx
  have hz : centers x = 0 := congrArg Subtype.val
    ((P.shiftProj_fixed ⟨_,hc⟩).symm.trans ha)
  apply Prod.ext _ hb
  funext i
  apply norm_le_zero_iff.mp
  refine norm_le le_rfl (fun z hz' => ?_)
  rw [hu i z hz',show eval 0 (x.1 i) = 0 from congrFun hz i,norm_zero]

def constantDisk (z : ℂ) : DiskAlgebra :=
  (disk_of_hol (f := fun _ => z) (fun _ _ => differentiableAt_const _)).choose

theorem constantDisk_eval (z v : ℂ) (hv : ‖v‖ ≤ 1) : eval v (constantDisk z) = z :=
  (disk_of_hol (f := fun _ => z) (fun _ _ => differentiableAt_const _)).choose_spec v hv

/-- A linear choice of normalization on all components simultaneously. -/
def normalized (P : Rows E B ι J) (x : Unknown ι B) : Unknown ι B :=
  (fun i => x.1 i - constantDisk ((P.anchor x).val i),x.2)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J] in
theorem normalized_anchor (P : Rows E B ι J) (x : Unknown ι B) : P.anchor (P.normalized x) = 0 := by
  have he : centers (P.normalized x) = centers x - (P.anchor x).val := by
    funext i
    change eval 0 (x.1 i - constantDisk _) = eval 0 (x.1 i) - _
    rw [map_sub,constantDisk_eval _ _ (by simp)]
  change P.shiftProj (centers (P.normalized x)) = 0
  rw [he,map_sub,P.shiftProj_fixed]
  exact sub_self _

omit [Fintype J] in
theorem normalized_value (h : P.Regular s) (x : Unknown ι B) (j : J) (z : ℂ)
    (hz : z ∈ P.K j) : P.value s (P.normalized x) j z = P.value s x j z := by
  have hz' : ‖z‖ ≤ 1 := by simpa [Disk,Metric.mem_closedBall] using P.sub j hz
  simp only [value,normalized,map_sub,constantDisk_eval _ z hz',
    constantDisk_eval _ _ (h.vertical _ _ hz).le,(P.anchor x).property j ⟨z,hz⟩]
  abel

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ B]

omit [FiniteDimensional ℂ B] in
theorem augmented_diff (h : P.Regular s) : DifferentiableAt ℂ P.augmented s := by
  let l := ContinuousLinearMap.inl ℂ P.CoordData ↥P.shifts
  let r := ContinuousLinearMap.inr ℂ P.CoordData ↥P.shifts
  have he : P.augmented = fun t => l.comp (P.operator t) + r.comp P.anchor := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    change (P.operator t x,P.anchor x) = (P.operator t x,0) + (0,P.anchor x)
    simp
  rw [he]
  exact ((differentiableAt_const l).clm_comp h.operator_diff).add (differentiableAt_const _)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] [NormedAddCommGroup E]
  [NormedSpace ℂ E] in
theorem augmented_bound (P : Rows E B ι J) (s : E) (x : Unknown ι B) :
    ‖x‖ ≤ ‖P.augmented s x‖ + ‖P.correction s x‖ := by
  refine (P.correction_bound s x).trans (add_le_add_left ?_ _)
  change ‖P.operator s x‖ ≤ ‖(P.operator s x,P.anchor x)‖
  rw [Prod.norm_def]
  exact le_max_left _ _

theorem injective_near (h : P.Regular s) (hr : P.ModuloConstants s) :
    ∀ᶠ t in 𝓝 s, Function.Injective (P.augmented t) := by
  obtain ⟨C,hC,hb⟩ := compact_bound (P.augmented s) (P.correction s)
    h.compact_correction (P.augmented_bound s) (augmented_injective h hr)
  filter_upwards [stable_bound (augmented_diff h).continuousAt hC hb] with t ht
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact norm_le_zero_iff.mp (by simpa only [hx,norm_zero,mul_zero] using ht x)

/-- Relations among the correcting functions vanish near the central fiber.
No connectedness of the graph of overlaps is required. -/
theorem correction_unique_near (h : P.Regular s) (hr : P.ModuloConstants s)
    (hn : P.normal = 0) :
    ∀ᶠ t in 𝓝 s, ∀ x : Unknown ι B,
      (∀ j z, z ∈ P.K j → P.value t x j z = 0) → x.2 = 0 := by
  filter_upwards [injective_near h hr,regular_near h,h.operator_eq] with t ht h' he
  intro x hx
  have hz : P.augmented t (P.normalized x) = 0 := by
    refine Prod.ext (Prod.ext ?_ ?_) (P.normalized_anchor x)
    · change (P.operator t (P.normalized x)).1 = 0
      funext j
      apply ContinuousMap.ext
      intro z
      rw [he,normalized_value h' x j _ z.property,hx j z z.property]
      rfl
    · change P.normal (P.normalized x) = 0
      rw [hn]
      rfl
  rw [← map_zero (P.augmented t)] at hz
  exact congrArg Prod.snd (ht hz)

variable (rhs : J → E → ℂ → ℂ)

theorem normalized_analytic (h : P.Regular s) (hr : P.ModuloConstants s)
    (hn : P.normal = 0) (hg : P.DataRegular rhs s)
    {u : E → Unknown ι B} (hu : ∀ᶠ t in 𝓝 s, ∀ j z, z ∈ P.K j →
      P.value t (u t) j z = rhs j t z) :
    let v := fun t => P.normalized (u t)
    AnalyticAt ℂ v s ∧ AnalyticAt ℂ (fun t => (u t).2) s ∧
      ∀ (i : ι) (z : ℂ), ‖z‖ < 1 →
        AnalyticAt ℂ (fun p : E × ℂ => eval p.2 ((v p.1).1 i)) (s,z) := by
  let v := fun t => P.normalized (u t)
  have hs : ∀ᶠ t in 𝓝 s, P.Solves rhs t (v t) := by
    filter_upwards [regular_near h,hu] with t ht hu'
    refine ⟨by rw [hn]; rfl,fun j z hz => ?_⟩
    exact (normalized_value ht (u t) j z hz).trans (hu' j z hz)
  let g : E → P.CoordData × P.shifts := fun t => (P.data rhs t,0)
  have he : ∀ᶠ t in 𝓝 s, P.augmented t (v t) = g t := by
    filter_upwards [solution_eventually rhs h hg hs] with t ht
    exact Prod.ext ht (P.normalized_anchor _)
  have hd : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ v t := by
    filter_upwards [regular_near h,injective_near h hr,data_near rhs hg,he.eventually_nhds]
      with t ht hi hg' he'
    have hdg : DifferentiableAt ℂ g t := (data_diff rhs hg').prodMk (differentiableAt_const _)
    exact (stable_solution (augmented_diff ht) hdg (P.correction t) ht.compact_correction
      (P.augmented_bound t) hi).2 v he'
  obtain ⟨U,hU,ho,hs⟩ := eventually_nhds_iff.mp hd
  have ha : AnalyticAt ℂ v s := differentiableOn_analyticOnNhd ho
    (fun t ht => (hU t ht).differentiableWithinAt) s hs
  refine ⟨ha,?_,?_⟩
  · have hd' : DifferentiableOn ℂ (fun t => (v t).2) U :=
      fun t ht => ((base (B := B) (ι := ι)).differentiableAt.comp t (hU t ht)).differentiableWithinAt
    exact differentiableOn_analyticOnNhd ho hd' s hs
  intro i z hz
  have H : DifferentiableOn ℂ (fun p : E × ℂ => eval p.2 ((v p.1).1 i))
      (U ×ˢ Metric.ball 0 1) := by
    intro p hp
    have he : DifferentiableAt ℂ eval p.2 := eval_hol (by simpa [Metric.mem_ball] using hp.2)
    have hc : DifferentiableAt ℂ (fun q : E × ℂ => (v q.1).1 i) p :=
      (coord (B := B) i).differentiableAt.comp p ((hU p.1 hp.1).comp p differentiableAt_fst)
    exact ((he.comp p differentiableAt_snd).clm_apply hc).differentiableWithinAt
  exact differentiableOn_analyticOnNhd (ho.prod Metric.isOpen_ball) H (s,z)
    ⟨hs,by simpa [Metric.mem_ball] using hz⟩

variable {H : E → Type} [∀ t, AddCommGroup (H t)] [∀ t, Module ℂ (H t)]

/-- A single central basis suffices. The target vector spaces need no topology
and no prior identifications with one another. The relation hypothesis uses
only ordinary holomorphic splittings on the individual fibers. -/
theorem basis_near (h : P.Regular s) (hr : P.ModuloConstants s) (hn : P.normal = 0)
    (L : ∀ t, B →ₗ[ℂ] H t)
    (hd : ∀ᶠ t in 𝓝 s, FiniteDimensional ℂ (H t) ∧
      Module.finrank ℂ B = Module.finrank ℂ (H t))
    (hrel : ∀ᶠ t in 𝓝 s, ∀ b : B, L t b = 0 → ∃ v : ι → DiskAlgebra,
      ∀ j z, z ∈ P.K j → P.value t (v,b) j z = 0) :
    ∀ᶠ t in 𝓝 s, Function.Bijective (L t) := by
  filter_upwards [correction_unique_near h hr hn,hd,hrel] with t hu hdim ht
  let _ := hdim.1
  have hi : Function.Injective (L t) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨v,hv⟩ := ht b hb
    exact hu (v,b) hv
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.2).mp hi⟩

/-- A local holomorphic solution of a moving Čech equation from fiberwise
solutions. The input does not assume any continuity of the chosen fiberwise
solutions. Normalization only changes the disk functions by constants shared
on overlapping charts. -/
theorem analytic_frame (h : P.Regular s) (hr : P.ModuloConstants s)
    (hn : P.normal = 0) (hg : P.DataRegular rhs s)
    (L : ∀ t, B →ₗ[ℂ] H t) (a : ∀ t, H t)
    (hd : ∀ᶠ t in 𝓝 s, FiniteDimensional ℂ (H t) ∧
      Module.finrank ℂ B = Module.finrank ℂ (H t))
    (hrel : ∀ᶠ t in 𝓝 s, ∀ b : B, L t b = 0 → ∃ v : ι → DiskAlgebra,
      ∀ j z, z ∈ P.K j → P.value t (v,b) j z = 0)
    (hsplit : ∀ᶠ t in 𝓝 s, ∀ b : B, L t b = -a t → ∃ v : ι → DiskAlgebra,
      ∀ j z, z ∈ P.K j → P.value t (v,b) j z = rhs j t z) :
    ∃ u : E → Unknown ι B, AnalyticAt ℂ u s ∧ AnalyticAt ℂ (fun t => (u t).2) s ∧
      (∀ i z, ‖z‖ < 1 → AnalyticAt ℂ
        (fun p : E × ℂ => eval p.2 ((u p.1).1 i)) (s,z)) ∧
      ∀ᶠ t in 𝓝 s, Function.Bijective (L t) ∧ L t (u t).2 = -a t ∧ P.Solves rhs t (u t) := by
  classical
  have hb := basis_near h hr hn L hd hrel
  have he : ∀ᶠ t in 𝓝 s, ∃ x : Unknown ι B, L t x.2 = -a t ∧
      ∀ j z, z ∈ P.K j → P.value t x j z = rhs j t z := by
    filter_upwards [hb,hsplit] with t ht hs
    obtain ⟨b,hb⟩ := ht.surjective (-a t)
    obtain ⟨v,hv⟩ := hs b hb
    exact ⟨(v,b),hb,hv⟩
  let Q := fun t (x : Unknown ι B) => L t x.2 = -a t ∧
    ∀ j z, z ∈ P.K j → P.value t x j z = rhs j t z
  let v : E → Unknown ι B := fun t => if ht : ∃ x, Q t x then ht.choose else 0
  have hv : ∀ᶠ t in 𝓝 s, Q t (v t) := by
    filter_upwards [he] with t ht
    change ∃ x, Q t x at ht
    simp only [v,dite_eq_left ht]
    exact ht.choose_spec
  obtain ⟨ha,ha',hh⟩ := normalized_analytic rhs h hr hn hg (u := v) (hv.mono fun _ h => h.2)
  refine ⟨fun t => P.normalized (v t),ha,ha',hh,?_⟩
  filter_upwards [regular_near h,hb,hv] with t ht hb' hv'
  refine ⟨hb',hv'.1,⟨by rw [hn]; rfl,fun j z hz => ?_⟩⟩
  exact (normalized_value ht (v t) j z hz).trans (hv'.2 j z hz)

end ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate.Rows
end

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod
namespace Cohomology

variable {n : ℕ}

open CechEstimate
open RelativeCurve
namespace Equations

variable {Y E B ι J : Type} [TopologicalSpace Y] [ChartedSpace (Coord 1) Y]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι]
  {P : Rows E B ι J} {t : E}

/-- A geometric realization on one fiber of the finite system of rows.
The bridge condition compares arbitrary pairs of overlapping disks through
one smaller disk, even when the pair itself was not included as a row. -/
structure Cover (P : Rows E B ι J) (t : E)
    (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord 1) Y] where
  A : ι → Set Y
  op : ∀ i, IsOpen (A i)
  param : ι → ℂ → Y
  read : ι → Y → ℂ
  read_hol : ∀ i y, y ∈ A i → ContMDiffAt 𝓘(ℂ,Coord 1) 𝓘(ℂ,ℂ) ⊤ (read i) y
  hol : ∀ i z, ‖z‖ ≤ 1 → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Coord 1) ⊤ (param i) z
  mem : ∀ i z, ‖z‖ ≤ 1 → param i z ∈ A i
  read_param : ∀ i z, ‖z‖ ≤ 1 → read i (param i z) = z
  param_read : ∀ i y, y ∈ A i → param i (read i y) = y
  target : ∀ j z, z ∈ P.K j → param (P.left j) z ∈ A (P.right j)
  vertical : ∀ j z, z ∈ P.K j → ‖P.w j t z‖ ≤ 1
  transition : ∀ j z, z ∈ P.K j →
    P.w j t z = read (P.right j) (param (P.left j) z)
  bridge : ∀ y, ∃ k, y ∈ A k ∧ ‖read k y‖ < 1 ∧
    ∀ i, y ∈ A i → ‖read i y‖ ≤ 1 →
    ∃ j, P.left j = i ∧ P.right j = k ∧ read i y ∈ P.K j

namespace Cover
variable (e : Cover P t Y)

def mid (i : ι) := {y | y ∈ e.A i ∧ ‖e.read i y‖ < 1}

theorem open_mid (i : ι) : IsOpen (e.mid i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hy,hz⟩
  exact inter_mem ((e.op i).mem_nhds hy)
    ((e.read_hol i y hy).continuousAt.norm.eventually (gt_mem_nhds hz))

theorem cover_mid (y : Y) : ∃ i, y ∈ e.mid i := by
  obtain ⟨i,hi,hz,_⟩ := e.bridge y
  exact ⟨i,hi,hz⟩

def Reads (v : ι → DiskAlgebra) (i : ι) (y : Y) : ℂ :=
  eval (e.read i y) (v i)

def Matches (v : ι → DiskAlgebra) (r : ι → Y → ℂ) : Prop :=
  ∀ j z, z ∈ P.K j →
    eval z (v (P.left j)) - eval (P.w j t z) (v (P.right j)) =
      r (P.left j) (e.param (P.left j) z) - r (P.right j) (e.param (P.left j) z)

variable {e} {r : ι → Y → ℂ} {v : ι → DiskAlgebra}

theorem Matches.compatible (h : e.Matches v r) (i k : ι) {y : Y}
    (hi : y ∈ e.A i) (hi' : ‖e.read i y‖ ≤ 1)
    (hk : y ∈ e.A k) (hk' : ‖e.read k y‖ ≤ 1) :
    e.Reads v i y - e.Reads v k y = r i y - r k y := by
  obtain ⟨l,_,_,hl⟩ := e.bridge y
  have H (a : ι) (ha : y ∈ e.A a) (ha' : ‖e.read a y‖ ≤ 1) :
      e.Reads v a y - e.Reads v l y = r a y - r l y := by
    obtain ⟨j,hj,hk,hz⟩ := hl a ha ha'
    have he := h j _ hz
    rw [e.transition j _ hz,hj,hk,e.param_read a y ha] at he
    exact he
  have hu := congrArg₂ (· - ·) (H i hi hi') (H k hk hk')
  simpa only [sub_sub_sub_cancel_right] using hu

variable (e)

theorem reads_hol (v : ι → DiskAlgebra) (i : ι) (y : Y) (hy : y ∈ e.mid i) :
    ContMDiffAt 𝓘(ℂ,Coord 1) 𝓘(ℂ,ℂ) ⊤ (e.Reads v i) y := by
  have hd : ContDiffAt ℂ ⊤ (fun z => eval z (v i)) (e.read i y) := by
    have hh : DifferentiableOn ℂ (fun z => eval z (v i)) (Metric.ball 0 1) := by
      intro z hz
      exact ((eval_hol (by simpa [Metric.mem_ball] using hz)).clm_apply
        (differentiableAt_const (v i))).differentiableWithinAt
    exact (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
      Metric.isOpen_ball hh _ (by simpa [Metric.mem_ball] using hy.2)).contDiffAt
  exact (contMDiffAt_iff_contDiffAt.mpr hd).comp y (e.read_hol i y hy.1)

theorem solves_of_null {p : Code (oxCoeff (Coord 1) Y) ⊤}
    (h : Represents p e.A r) (hp : cls _ p = 0) :
    ∃ v, e.Matches v r := by
  obtain ⟨u,hu⟩ := h.splits_of_null ((cls_zero _).trans hp.symm)
  have hd (i : ι) (z : ℂ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (u i ∘ e.param i) z := by
    have ho : ∀ᶠ x in 𝓝 (e.param i z), ContMDiffAt 𝓘(ℂ,Coord 1) 𝓘(ℂ,ℂ) ⊤ (u i) x :=
      hu.1 i _ trivial (e.mem i z hz)
    exact (contMDiffAt_iff_contDiffAt.mp
      (ho.self_of_nhds.comp z (e.hol i z hz))).differentiableAt (by simp)
  choose v hv using fun i => disk_of_hol (hd i)
  refine ⟨v,fun j z hz => ?_⟩
  have hz' : ‖z‖ ≤ 1 := by simpa [Disk,Metric.mem_closedBall] using P.sub j hz
  have hw := e.target j z hz
  rw [hv _ _ hz',hv _ _ (e.vertical j z hz),Function.comp_apply,Function.comp_apply,
    e.transition j z hz,e.param_read _ _ hw]
  exact hu.2 _ _ _ trivial (e.mem _ _ hz') hw

theorem null_of_solves {p : Code (oxCoeff (Coord 1) Y) ⊤}
    (h : Represents p e.A r) (hv : e.Matches v r) : cls _ p = 0 := by
  have h' : Represents p e.mid r := fun i y h₁ h₂ => h i y h₁ h₂.1
  have hs : Splits (oxCoeff (Coord 1) Y) ⊤ e.mid r (e.Reads v) := by
    refine ⟨?_,fun i k _ _ hi hk => hv.compatible i k hi.1 hi.2.le hk.1 hk.2.le⟩
    intro i y _ hy
    exact ((e.open_mid i).eventually_mem hy).mono fun z hz => e.reads_hol v i z hz
  exact (h'.null_of_splits ox_stable e.open_mid (fun y _ => e.cover_mid y) hs).symm.trans
    (cls_zero _)

variable [CompactSpace Y] [IsManifold 𝓘(ℂ,Coord 1) ∞ Y]

/-- Local solutions of the homogeneous equation are constant on each
closed disk. This does not require the fiber to be connected. -/
theorem constant_on_disks (h : e.Matches v 0) :
    ∀ i z, ‖z‖ ≤ 1 → eval z (v i) = eval 0 (v i) := by
  classical
  let g : Y → ℂ := fun y => e.Reads v (e.cover_mid y).choose y
  have he (i : ι) (y : Y) (hi : y ∈ e.A i) (hz : ‖e.read i y‖ ≤ 1) :
      e.Reads v i y = g y := by
    obtain ⟨hk,hk'⟩ := (e.cover_mid y).choose_spec
    have he := h.compatible i _ hi hz hk hk'.le
    exact sub_eq_zero.mp (he.trans (sub_self _))
  have hg : MDifferentiable 𝓘(ℂ,Coord 1) 𝓘(ℂ,ℂ) g := by
    intro y
    obtain ⟨i,hi⟩ := e.cover_mid y
    have hh : g =ᶠ[𝓝 y] e.Reads v i :=
      ((e.open_mid i).eventually_mem hi).mono fun z hz => (he i z hz.1 hz.2.le).symm
    exact ((e.reads_hol v i y hi).mdifferentiableAt (by simp)).congr_of_eventuallyEq hh
  intro i z hz
  have hb : IsPreconnected ((e.param i) '' Metric.closedBall 0 1) :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).isPreconnected.image _ fun w hw =>
      (e.hol i w (by simpa [Metric.mem_closedBall] using hw)).continuousAt.continuousWithinAt
  have ha (w : ℂ) (hw : ‖w‖ ≤ 1) : eval w (v i) = g (e.param i w) := by
    have H := he i _ (e.mem i w hw) (by rw [e.read_param i w hw]; exact hw)
    rwa [Reads,e.read_param i w hw] at H
  rw [ha z hz,ha 0 (by simp)]
  exact hg.isLocallyConstant.apply_eq_of_isPreconnected hb
    ⟨z,by simpa [Metric.mem_closedBall] using hz,rfl⟩ ⟨0,by simp,rfl⟩

end Cover
end Equations

end Cohomology

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod
namespace Cohomology

variable {n : ℕ}

open CechEstimate
namespace Equations
variable {Y E I ι J : Type} [TopologicalSpace Y] [ChartedSpace (Coord 1) Y]
  [Fintype I] [Fintype ι]
  {P : Rows E (I → ℂ) ι J} {t : E}

abbrev OCode (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord 1) Y] :=
  Code (oxCoeff (Coord 1) Y) ⊤

def classMap (q : I → OCode Y) : (I → ℂ) →ₗ[ℂ] HolOne 1 Y where
  toFun b := ∑ i, b i • cls _ (q i)
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,
    RingHom.id_apply]

def system (p : OCode Y) (q : I → OCode Y) (b : I → ℂ) : OCode Y :=
  mixCode p q (fun i _ => b i) (fun _ _ _ => Eventually.of_forall fun _ => contMDiffAt_const)

theorem system_class (p : OCode Y) (q : I → OCode Y) (b : I → ℂ) :
    cls _ (system p q b) = cls _ p + classMap q b := by
  apply cls_add_sum q p (system p q b) b
  intro x y
  exact mix_apply (p.rep x) (fun i => (q i).rep x) (fun i _ => b i) y

namespace Cover
variable {e : Cover P t Y}

def dataOK (e : Cover P t Y) (p : OCode Y) (rhs : J → ℂ → ℂ) : Prop :=
  ∃ r : ι → Y → ℂ, Represents p e.A r ∧
    ∀ j z, z ∈ P.K j →
      rhs j z = r (P.left j) (e.param (P.left j) z) - r (P.right j) (e.param (P.left j) z)

def matrixOK (e : Cover P t Y) (q : I → OCode Y) : Prop :=
  ∃ R : I → ι → Y → ℂ, (∀ i, Represents (q i) e.A (R i)) ∧
    ∀ j z, z ∈ P.K j → ∀ b : I → ℂ,
      P.M j t z b = ∑ i, b i *
        (R i (P.left j) (e.param (P.left j) z) - R i (P.right j) (e.param (P.left j) z))

theorem dataOK_zero (e : Cover P t Y) :
    e.dataOK (unrestricted _ ⊤ 0) 0 := by
  refine ⟨0,?_,?_⟩
  · intro i x _ _
    change (0 : Y → ℂ) - 0 ∈ _
    rw [sub_zero]
    exact (oxCoeff _ _ x).zero_mem
  · intros
    exact (sub_self _).symm

variable {p : OCode Y} {q : I → OCode Y} {rhs : J → ℂ → ℂ}

theorem matches_system (hp : e.dataOK p rhs) (hq : e.matrixOK q) (b : I → ℂ) :
    ∃ r, Represents (system p q b) e.A r ∧
      ∀ v, ((∀ j z, z ∈ P.K j → P.value t (v,b) j z = rhs j z) ↔ e.Matches v r) := by
  obtain ⟨r,hr,he⟩ := hp
  obtain ⟨R,hR,hM⟩ := hq
  refine ⟨_,hr.mixCode hR (fun i _ => b i)
    (fun _ _ _ => Eventually.of_forall fun _ => contMDiffAt_const),fun v => ?_⟩
  unfold Matches
  apply forall_congr'
  intro j
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  rw [Rows.value,he j z hz,hM j z hz b]
  simp only [mix_apply,mul_sub,Finset.sum_sub_distrib]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem class_iff (hp : e.dataOK p rhs) (hq : e.matrixOK q) (b : I → ℂ) :
    classMap q b = -cls _ p ↔ ∃ v : ι → DiskAlgebra,
      ∀ j z, z ∈ P.K j → P.value t (v,b) j z = rhs j z := by
  obtain ⟨r,hr,hv⟩ := matches_system hp hq b
  have hz : cls _ (system p q b) = 0 ↔ classMap q b = -cls _ p := by
    rw [system_class,add_comm,eq_neg_iff_add_eq_zero]
  rw [← hz]
  constructor
  · intro h
    obtain ⟨v,hv'⟩ := e.solves_of_null hr h
    exact ⟨v,(hv v).mpr hv'⟩
  · rintro ⟨v,hu⟩
    exact e.null_of_solves hr ((hv v).mp hu)

theorem relation_iff (hq : e.matrixOK q) (b : I → ℂ) :
    classMap q b = 0 ↔ ∃ v : ι → DiskAlgebra,
      ∀ j z, z ∈ P.K j → P.value t (v,b) j z = 0 := by
  simpa only [cls_zero,neg_zero,Pi.zero_apply] using class_iff e.dataOK_zero hq b

theorem modulo_constants [CompactSpace Y] [IsManifold 𝓘(ℂ,Coord 1) ∞ Y]
    (hq : e.matrixOK q) (hi : Function.Injective (classMap q)) :
    P.ModuloConstants t := by
  rintro ⟨v,b⟩ h
  have hb := hi (((relation_iff hq b).mpr ⟨v,h⟩).trans (map_zero _).symm)
  subst b
  refine ⟨rfl,e.constant_on_disks ?_⟩
  intro j z hz
  simpa only [Rows.value,map_zero,add_zero,Pi.zero_apply,sub_zero] using h j z hz
end Cover

section Family
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype J] {s : E} (rhs : J → E → ℂ → ℂ)
  {Z : E → Type} [∀ t, TopologicalSpace (Z t)] [∀ t, ChartedSpace (Coord 1) (Z t)]
  [CompactSpace (Z s)] [IsManifold 𝓘(ℂ,Coord 1) ∞ (Z s)]

/-- Čech comparison on a moving finite cover of compact curves. Each class
is an actual structure-sheaf class, and the only basis test is on the central
curve. The solution is holomorphic both as a tuple of disk functions and
after evaluation on moving interior points. -/
theorem moving_holomorphic_basis
    (h : P.Regular s) (hn : P.normal = 0) (hg : P.DataRegular rhs s)
    (q : ∀ t, I → OCode (Z t)) (p : ∀ t, OCode (Z t))
    (hi : Function.Injective (classMap (q s)))
    (hd : ∀ᶠ t in 𝓝 s, FiniteDimensional ℂ (HolOne 1 (Z t)) ∧
      Module.finrank ℂ (I → ℂ) = Module.finrank ℂ (HolOne 1 (Z t)))
    (he : ∀ᶠ t in 𝓝 s, ∃ e : Cover P t (Z t), e.matrixOK (q t) ∧
      e.dataOK (p t) (fun j => rhs j t)) :
    ∃ u : E → Unknown ι (I → ℂ), AnalyticAt ℂ u s ∧ AnalyticAt ℂ (fun t => (u t).2) s ∧
      (∀ i z, ‖z‖ < 1 → AnalyticAt ℂ
        (fun r : E × ℂ => eval r.2 ((u r.1).1 i)) (s,z)) ∧
      ∀ᶠ t in 𝓝 s, Function.Bijective (classMap (q t)) ∧
        classMap (q t) (u t).2 = -cls _ (p t) ∧ P.Solves rhs t (u t) := by
  obtain ⟨e,hq,_⟩ := he.self_of_nhds
  refine Rows.analytic_frame rhs h (Cover.modulo_constants hq hi) hn hg
    (fun t => classMap (q t)) (fun t => cls _ (p t)) hd ?_ ?_
  · filter_upwards [he] with t ht
    obtain ⟨e,hq,_⟩ := ht
    exact fun b => (Cover.relation_iff hq b).mp
  · filter_upwards [he] with t ht
    obtain ⟨e,hq,hp⟩ := ht
    exact fun b => (Cover.class_iff hp hq b).mp
end Family

end Equations

end Cohomology

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
