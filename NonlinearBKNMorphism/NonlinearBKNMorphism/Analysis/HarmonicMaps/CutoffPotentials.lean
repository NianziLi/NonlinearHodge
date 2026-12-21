import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantDensityVariation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Li–Sheng, arXiv:2602.13838v3, §5, Proposition 5.27.
Affine coordinates on normalized Kähler potentials and the open positivity
condition for a family of perturbations. We use the affine gauge of the
Mabuchi connection, subtracting the value at a fixed point of the fiber.
The representative of an affine coordinate u is u minus its Monge–Ampère
energy. The energy, reference measure and complex Hessian are those of
ImmersionSecondFormNormality.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold Classical
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet.Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma sumSmooth {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun z => ∑ i ∈ s, f i z) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma prodSmooth {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun z => ∏ i ∈ s, f i z) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

def dd (f : E → ℝ) (a x : E) : ℝ := fderiv ℝ f x a

lemma varyingD {f : E → F → ℝ} {g : E → F} {x : E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x, g x))
    (hg : ContDiffAt ℝ ∞ g x) (a : F) :
    ContDiffAt ℝ ∞ (fun z => dd (f z) a (g z)) x := by
  have hd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (f z) (g z)) x :=
    h.fderiv hg (by simp)
  exact hd.clm_apply contDiffAt_const

lemma ddSmooth {f : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ f x) (a : E) :
    ContDiffAt ℝ ∞ (dd f a) x := by
  have ht : ContDiffAt ℝ ∞ (Function.uncurry (fun _ : E => f)) (x,x) :=
    h.comp (x,x) contDiffAt_snd
  exact varyingD (f := fun _ : E => f) (g := id) ht contDiffAt_id a

lemma rightD {f : E → F → ℝ} {x : E} {y : F}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x,y)) (a : F) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun s => dd (f s) a)) (x,y) := by
  let g (r : E × F) := f r.1
  have hi : ContDiffAt ℝ ∞ (fun r : (E × F) × F => (r.1.1,r.2)) ((x,y),y) :=
    (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have hg : ContDiffAt ℝ ∞
      (Function.uncurry f ∘ (fun r : (E × F) × F => (r.1.1,r.2))) ((x,y),y) :=
    h.comp ((x,y),y) hi
  exact varyingD (f := g) (g := Prod.snd) hg contDiffAt_snd a

lemma tube {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {a : P} {s : Set Q} {R : P → Q → Prop} (hs : IsCompact s)
    (h : ∀ b ∈ s, ∀ᶠ p in 𝓝 (a,b), R p.1 p.2) :
    ∀ᶠ t in 𝓝 a, ∀ b ∈ s, R t b := by
  let V := interior {p : P × Q | R p.1 p.2}
  have hv : ({a} : Set P) ×ˢ s ⊆ V := by
    rintro ⟨t,b⟩ ⟨ht,hb⟩
    have e : t = a := ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h b hb)
  obtain ⟨u,v,hu,_,hau,hsv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hv
  filter_upwards [hu.mem_nhds (hau (mem_singleton a))] with t ht
  intro b hb
  exact interior_subset (huv (show (t,b) ∈ u ×ˢ v from ⟨ht,hsv hb⟩))

section Matrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma detSmooth {M : E → Matrix ι ι ℝ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => M z i j) x) :
    ContDiffAt ℝ ∞ (fun z => (M z).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply sumSmooth
  intro s _
  apply ContDiffAt.mul contDiffAt_const
  apply prodSmooth
  intro i _
  exact h _ _

/-- A component of the raised covector, by Cramer's rule. -/
def cramerVal (M : Matrix ι ι ℝ) (v : ι → ℝ) (k : ι) : ℝ :=
  (Matrix.of fun i j => if j = k then v i else M i j).det / M.det

lemma cramerSmooth {M : E → Matrix ι ι ℝ} {v : E → ι → ℝ} {x : E}
    (k : ι) (hm : ∀ i j, ContDiffAt ℝ ∞ (fun z => M z i j) x)
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun z => v z i) x) (hn : (M x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => cramerVal (M z) (v z) k) x := by
  unfold cramerVal
  apply ContDiffAt.div _ (detSmooth hm) hn
  apply detSmooth
  intro i j
  by_cases e : j = k
  · simp only [Matrix.of_apply, if_pos e]
    exact hv i
  · simp only [Matrix.of_apply, if_neg e]
    exact hm i j

/-- Principal minors, with identity rows and columns on the complement. -/
def minorBlock (M : Matrix ι ι ℝ) (s : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i ∈ s ∧ j ∈ s then M i j else if i = j then 1 else 0

/-- The principal-minor criterion for a real symmetric positive form. -/
def positiveForm (M : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, 0 < (minorBlock M s).det

lemma positiveDet {M : Matrix ι ι ℝ} (h : positiveForm M) : 0 < M.det := by
  have e : minorBlock M Finset.univ = M := by
    ext i j
    simp [minorBlock]
  simpa only [e] using h Finset.univ

lemma positiveNear {M : E → Matrix ι ι ℝ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => M z i j) x)
    (hp : positiveForm (M x)) : ∀ᶠ z in 𝓝 x, positiveForm (M z) := by
  unfold positiveForm
  apply Filter.eventually_all.mpr
  intro s
  have hd : ContDiffAt ℝ ∞ (fun z => (minorBlock (M z) s).det) x := by
    apply detSmooth
    intro i j
    by_cases e : i ∈ s ∧ j ∈ s
    · simp only [minorBlock, Matrix.of_apply, if_pos e]
      exact h i j
    · simp only [minorBlock, Matrix.of_apply, if_neg e]
      exact contDiffAt_const
  exact hd.continuousAt.tendsto (isOpen_Ioi.mem_nhds
    (show (minorBlock (M x) s).det ∈ Ioi (0 : ℝ) from hp s))
end Matrices

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ]

/-- Holomorphic coordinate changes, also expressed in their underlying
real smooth coordinates for the mixed spatial and fiber derivatives. -/
def ComplexCharts (m : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Cn m) Y] : Prop :=
  ∀ p q : Y, ∀ z ∈ (chartAt (Cn m) p).target,
    (chartAt (Cn m) p).symm z ∈ (chartAt (Cn m) q).source →
    ContDiffAt ℝ ∞ ((chartAt (Cn m) q) ∘ (chartAt (Cn m) p).symm) z ∧
    DifferentiableAt ℂ ((chartAt (Cn m) q) ∘ (chartAt (Cn m) p).symm) z

variable (K : KahlerData m Y μ)

def leaf (p : Y) (u : Y → ℝ) (z : Cn m) : ℝ := u ((chartAt (Cn m) p).symm z)

def FiberSmooth (u : E → Y → ℝ) (x : E) : Prop :=
  ∀ p : Y, ∀ z ∈ K.patch p,
    ContDiffAt ℝ ∞ (Function.uncurry (fun s => leaf p (u s))) (x,z)

variable {K}

lemma FiberSmooth.precomp {u : E → Y → ℝ} {g : F → E} {y : F}
    (h : FiberSmooth K u (g y)) (hg : ContDiffAt ℝ ∞ g y) :
    FiberSmooth K (fun z => u (g z)) y := by
  intro p z hz
  have hi : ContDiffAt ℝ ∞ (fun r : F × Cn m => (g r.1,r.2)) (y,z) :=
    (hg.comp (y,z) contDiffAt_fst).prodMk contDiffAt_snd
  exact (h p z hz).comp (y,z) hi

lemma FiberSmooth.congr {u v : E → Y → ℝ} {x : E}
    (h : FiberSmooth K u x) (he : v =ᶠ[𝓝 x] u) : FiberSmooth K v x := by
  intro p z hz
  apply (h p z hz).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (x,z)).eventually he] with r hr
  exact congrFun hr _

lemma FiberSmooth.slice {u : E → Y → ℝ} {x : E} (h : FiberSmooth K u x)
    (p : Y) (z : Cn m) (hz : z ∈ K.patch p) :
    ContDiffAt ℝ ∞ (leaf p (u x)) z := by
  have hi : ContDiffAt ℝ ∞ (fun w : Cn m => (x,w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (h p z hz).comp z hi

lemma FiberSmooth.eval {u : E → Y → ℝ} {x : E} (h : FiberSmooth K u x)
    (y : Y) : ContDiffAt ℝ ∞ (fun s => u s y) x := by
  let z := chartAt (Cn m) y y
  have hi : ContDiffAt ℝ ∞ (fun s : E => (s,z)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hs := (h y z (K.center y)).comp x hi
  simpa only [Function.comp_def, Function.uncurry, leaf, z,
    (chartAt (Cn m) y).left_inv (mem_chart_source (Cn m) y)] using hs

def spatialD (u : E → Y → ℝ) (a x : E) (y : Y) : ℝ :=
  dd (fun z => u z y) a x

lemma FiberSmooth.spatial {u : E → Y → ℝ} {x : E}
    (h : FiberSmooth K u x) (a : E) : FiberSmooth K (spatialD u a) x := by
  intro p z hz
  let g (r : E × Cn m) (s : E) := leaf p (u s) r.2
  have hi : ContDiffAt ℝ ∞ (fun r : (E × Cn m) × E => (r.2,r.1.2)) ((x,z),x) :=
    contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)
  have hg : ContDiffAt ℝ ∞
      (Function.uncurry (fun s => leaf p (u s)) ∘
        (fun r : (E × Cn m) × E => (r.2,r.1.2))) ((x,z),x) :=
    (h p z hz).comp ((x,z),x) hi
  exact varyingD (f := g) (g := Prod.fst) hg contDiffAt_fst a

variable (K)

private lemma radiusExists (p : Y) : ∃ r : ℝ, 0 < r ∧
    closedBall (chartAt (Cn m) p p) r ⊆ K.patch p :=
  Metric.nhds_basis_closedBall.mem_iff.mp ((K.open_patch p).mem_nhds (K.center p))

private def gate (p : Y) : ContDiffBump (chartAt (Cn m) p p) :=
  let r := (radiusExists K p).choose
  let hr : 0 < r := (radiusExists K p).choose_spec.1
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

def box (p : Y) : Set (Cn m) := closedBall (chartAt (Cn m) p p) (gate K p).rOut

lemma boxInside (p : Y) : box K p ⊆ K.patch p := (radiusExists K p).choose_spec.2

private def lit (p : Y) : Set Y :=
  {y | y ∈ (chartAt (Cn m) p).source ∧
    chartAt (Cn m) p y ∈ ball (chartAt (Cn m) p p) (gate K p).rOut}

private lemma litOpen (p : Y) : IsOpen (lit K p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact inter_mem ((chartAt (Cn m) p).open_source.mem_nhds hy.1)
    (((chartAt (Cn m) p).continuousAt hy.1).tendsto (isOpen_ball.mem_nhds hy.2))

private lemma finiteWindows : ∃ s : Finset Y, (univ : Set Y) ⊆ ⋃ p ∈ s, lit K p := by
  apply isCompact_univ.elim_finite_subcover (lit K) (litOpen K)
  intro y _
  exact mem_iUnion.mpr ⟨y, mem_chart_source (Cn m) y,
    mem_ball_self (show 0 < (gate K y).rOut from (radiusExists K y).choose_spec.1)⟩

def windows : Finset Y := (finiteWindows K).choose

private lemma gateActive (p : Y) (z : Cn m) :
    gate K p z ≠ 0 ↔ z ∈ ball (chartAt (Cn m) p p) (gate K p).rOut := by
  change z ∈ Function.support (⇑(gate K p)) ↔ _
  rw [(gate K p).support_eq]

private def term (f : Y → E → Cn m → ℝ) (p : Y) (x : E) (y : Y) : ℝ :=
  let c := chartAt (Cn m) p
  if y ∈ c.source then (gate K p (c y)) ^ 2 * f p x (c y) else 0

def blend (f : Y → E → Cn m → ℝ) (x : E) (y : Y) : ℝ :=
  ∑ p ∈ windows K, term K f p x y

lemma weightPos (x : E) (y : Y) :
    0 < blend K (fun _ _ _ => 1) x y := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp ((finiteWindows K).choose_spec (mem_univ y))
  obtain ⟨hw,hy⟩ := mem_iUnion.mp hp
  unfold blend
  refine Finset.sum_pos' (fun q _ => ?_) ⟨p,hw,?_⟩
  · unfold term
    dsimp only
    split
    · exact mul_nonneg (sq_nonneg _) zero_le_one
    · exact le_rfl
  · unfold term
    dsimp only
    rw [if_pos hy.1]
    exact mul_pos (sq_pos_of_ne_zero ((gateActive K p _).mpr hy.2)) zero_lt_one

private lemma zeroTerm (f : Y → E → Cn m → ℝ) (p : Y) (x : E) (y : Y)
    (h : y ∉ (chartAt (Cn m) p).symm '' box K p) : term K f p x y = 0 := by
  let c := chartAt (Cn m) p
  by_cases hy : y ∈ c.source
  · have he : gate K p (c y) = 0 := by
      by_contra hn
      exact h ⟨c y, ball_subset_closedBall ((gateActive K p _).mp hn), c.left_inv hy⟩
    change (if y ∈ c.source then (gate K p (c y)) ^ 2 * f p x (c y) else 0) = 0
    rw [if_pos hy,he]
    simp
  · change (if y ∈ c.source then (gate K p (c y)) ^ 2 * f p x (c y) else 0) = 0
    rw [if_neg hy]

lemma blendSmooth (hY : ComplexCharts m Y) {f : Y → E → Cn m → ℝ} {x : E}
    (hf : ∀ p ∈ windows K, ∀ w ∈ box K p,
      ContDiffAt ℝ ∞ (Function.uncurry (f p)) (x,w)) :
    FiberSmooth K (blend K f) x := by
  intro q z hz
  let e := chartAt (Cn m) q
  change ContDiffAt ℝ ∞ (fun r : E × Cn m =>
    ∑ p ∈ windows K, term K f p r.1 (e.symm r.2)) (x,z)
  apply sumSmooth
  intro p hp
  let c := chartAt (Cn m) p
  have hct : ContinuousAt (fun r : E × Cn m => e.symm r.2) (x,z) :=
    (e.symm.continuousAt (K.inside q hz)).comp continuousAt_snd
  have hbox : box K p ⊆ c.target := fun _ hw => K.inside p (boxInside K p hw)
  by_cases h : e.symm z ∈ c.symm '' box K p
  · obtain ⟨w,hw,he⟩ := h
    have hc : e.symm z ∈ c.source := by
      rw [← he]
      exact c.map_target (hbox hw)
    have hw' : c (e.symm z) ∈ box K p := by
      rw [← he,c.right_inv (hbox hw)]
      exact hw
    have ht : ContDiffAt ℝ ∞
        ((c ∘ e.symm) ∘ (Prod.snd : E × Cn m → Cn m)) (x,z) :=
      (hY q p z (K.inside q hz) hc).1.comp (x,z) contDiffAt_snd
    have hb : ContDiffAt ℝ ∞ (⇑(gate K p)) (c (e.symm z)) :=
      (gate K p).contDiff.contDiffAt
    have hs := ((hb.comp (x,z) ht).pow 2).mul
      ((hf p hp _ hw').comp (x,z) (contDiffAt_fst.prodMk ht))
    apply hs.congr_of_eventuallyEq
    have hn : ∀ᶠ r : E × Cn m in 𝓝 (x,z), e.symm r.2 ∈ c.source :=
      hct.tendsto (c.open_source.mem_nhds hc)
    filter_upwards [hn] with r hr
    change (if e.symm r.2 ∈ c.source then _ else 0) = _
    rw [if_pos hr]
    rfl
  · have hk : IsCompact (c.symm '' box K p) :=
      (isCompact_closedBall _ _).image_of_continuousOn (c.symm.continuousOn.mono hbox)
    have hn : ∀ᶠ r : E × Cn m in 𝓝 (x,z), e.symm r.2 ∉ c.symm '' box K p :=
      hct.tendsto (hk.isClosed.isOpen_compl.mem_nhds h)
    apply (show ContDiffAt ℝ ∞ (fun _ : E × Cn m => (0 : ℝ)) (x,z) from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [hn] with r hr
    exact zeroTerm K f p r.1 _ hr

/-- Real coordinate directions of a holomorphic chart. -/
def realAxis (i : Fin m × Bool) : Cn m :=
  fun j => if i.1 = j then if i.2 then Complex.I else 1 else 0

/-- The real Kähler metric of the local potential, in the convention
ω = i ∂∂bar φ. Its real matrix is the J-invariant part of the Hessian. -/
def fiberMatrix (p : Y) (u : Y → ℝ) (z : Cn m) :
    Matrix (Fin m × Bool) (Fin m × Bool) ℝ :=
  let f := fun w => K.potential p w + leaf p u w
  Matrix.of fun i j =>
    (dd (dd f (realAxis i)) (realAxis j) z +
     dd (dd f (Complex.I • realAxis i)) (Complex.I • realAxis j) z) * (2 : ℝ)⁻¹

def positivePot (u : Y → ℝ) : Prop :=
  ∀ p ∈ windows K, ∀ z ∈ box K p, positiveForm (fiberMatrix K p u z)

lemma fiberMatrixSmooth {u : E → Y → ℝ} {x : E} (h : FiberSmooth K u x)
    (p : Y) (z : Cn m) (hz : z ∈ K.patch p) (i j : Fin m × Bool) :
    ContDiffAt ℝ ∞ (fun r : E × Cn m => fiberMatrix K p (u r.1) r.2 i j) (x,z) := by
  let f (s : E) (w : Cn m) := K.potential p w + leaf p (u s) w
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,z) :=
    ((K.smooth p z hz).comp (x,z) contDiffAt_snd).add (h p z hz)
  exact ((rightD (rightD hf (realAxis i)) (realAxis j)).add
    (rightD (rightD hf (Complex.I • realAxis i)) (Complex.I • realAxis j))).mul
      contDiffAt_const

lemma positivePotNear {u : E → Y → ℝ} {x : E} (h : FiberSmooth K u x)
    (hp : positivePot K (u x)) : ∀ᶠ s in 𝓝 x, positivePot K (u s) := by
  have hw : ∀ p : ↥(windows K), ∀ᶠ s in 𝓝 x,
      ∀ z ∈ box K p.1, positiveForm (fiberMatrix K p.1 (u s) z) := by
    intro p
    apply tube (show IsCompact (box K p.1) from isCompact_closedBall _ _)
    intro z hz
    exact positiveNear (M := fun r : E × Cn m => fiberMatrix K p.1 (u r.1) r.2)
      (fiberMatrixSmooth K h p.1 z (boxInside K p.1 hz)) (hp p.1 p.2 z hz)
  filter_upwards [Filter.eventually_all.mpr hw] with s hs
  exact fun p hpp => hs ⟨p,hpp⟩

/-- A point of the affine potential chart. The finitely many closed
coordinate balls cover Y and test strict positivity everywhere. -/
def Admissible (o : Y) (u : Y → ℝ) : Prop :=
  u o = 0 ∧ (∀ p : Y, ∀ z ∈ K.patch p, ContDiffAt ℝ ∞ (leaf p u) z) ∧
    positivePot K u

private lemma continuousPot {o : Y} {u : Y → ℝ} (h : Admissible K o u) :
    Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let c := chartAt (Cn m) p
  have hc : ContinuousAt (fun y => leaf p u (c y)) p :=
    (h.2.1 p _ (K.center p)).continuousAt.comp (c.continuousAt (mem_chart_source _ p))
  apply hc.congr
  filter_upwards [c.open_source.mem_nhds (mem_chart_source _ p)] with y hy
  change u (c.symm (c y)) = u y
  rw [c.left_inv hy]

/-- The normalized representative obtained by applying the paper's
Monge–Ampère normalization to a positive affine coordinate. -/
def normRep (o : Y) (u : {v : Y → ℝ // Admissible K o v}) (y : Y) : ℝ :=
  u.val y - mongeAmpereEnergy K ⟨u.val, continuousPot K u.property⟩

/-- Image presentation of the normalized potentials in the affine gauge. -/
abbrev Pot (o : Y) := ↥(Set.range (normRep K o))

variable {K} {o : Y}

def gauge (q : Pot K o) (y : Y) : ℝ := q.val y - q.val o

def fromPot (u : {v : Y → ℝ // Admissible K o v}) : Pot K o :=
  ⟨normRep K o u, u, rfl⟩

lemma gaugeFrom (u : {v : Y → ℝ // Admissible K o v}) :
    gauge (fromPot u) = u.val := by
  funext y
  simp only [gauge,fromPot,normRep,u.property.1]
  ring

lemma gaugeGood (q : Pot K o) : Admissible K o (gauge q) := by
  obtain ⟨u,hu⟩ := q.property
  have he : fromPot u = q := Subtype.ext hu
  rw [← he,gaugeFrom]
  exact u.property

lemma gaugeInjective : Function.Injective (gauge (K := K) (o := o)) := by
  intro q r h
  obtain ⟨u,hu⟩ := q.property
  obtain ⟨v,hv⟩ := r.property
  have eu : fromPot u = q := Subtype.ext hu
  have ev : fromPot v = r := Subtype.ext hv
  rw [← eu,← ev,gaugeFrom,gaugeFrom] at h
  rw [← eu,← ev,show u = v from Subtype.ext h]

/-- A total extension of the inverse chart. The fallback is only used
outside the domain on which the local variation is constructed. -/
def restore (q : Pot K o) (u : Y → ℝ) : Pot K o :=
  if h : Admissible K o u then fromPot ⟨u,h⟩ else q

theorem gaugeRestore (q : Pot K o) (u : Y → ℝ) (h : Admissible K o u) :
    gauge (restore q u) = u := by
  rw [restore,dif_pos h,gaugeFrom]

end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet.Cutoff
end
