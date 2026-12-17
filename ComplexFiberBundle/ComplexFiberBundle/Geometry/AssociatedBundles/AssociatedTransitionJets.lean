import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedFormCoordinates

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff Classical
open NzLean.HolomorphicConnections.ReductionCharts
open NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Corollary236
universe u w

section Transition

variable {E G Y : Type u} (F : Type u)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Group G]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y]

/-- Tangent map of the inverse of a fixed fiber transition. -/
def back (g : G) (y : Y) : F →L[ℂ] F :=
  fderiv ℂ (fun z : F => chartAt F y (g⁻¹ • (chartAt F (g • y)).symm z))
    (chartAt F (g • y) (g • y))

/-- Base derivative of the moving transition, expressed in the j frame. -/
def motion (k : E → G) (x : E) (y : Y) : E →L[ℂ] F :=
  fderiv ℂ (fun z : E => chartAt F y ((k x)⁻¹ • (k z • y))) x

variable {F} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]

/-- The chain rule for the principal gauge jet acting on a fiber point.
The two summands come from the base and group variables respectively. -/
theorem jet_action (h : ActionHol V G F Y) (K : LieCharts V G)
    {k : E → G} {x : E} (hk : HolAt V k x) (v : E) (a : V) (y : Y) :
    rho V G F y (jet V k x (v,a)) = motion F k x y v +
      back F (k x) y (rho V G F (k x • y) a) := by
  let e := chartAt V (1 : G)
  let o := e 1
  let c := chartAt F y
  let b := fun z : E × V => (k x)⁻¹ * e.symm z.2 * k z.1
  have he : (1 : G) ∈ e.source := mem_chart_source V 1
  have e0 : e.symm o = 1 := e.left_inv he
  have b0 : b (x,o) = 1 := by
    change (k x)⁻¹ * e.symm o * k x = 1
    rw [e0, mul_one, inv_mul_cancel]
  have hi : ContDiffAt ℂ ∞ (fun z : E × V => (x,z)) (x,o) :=
    contDiffAt_const.prodMk contDiff_id.contDiffAt
  have hd : HasFDerivAt (fun z => e (b z)) (jet V k x) (x,o) :=
    (((joint_hol K hk).comp (x,o) hi).differentiableAt (by simp)).hasFDerivAt
  have hb : ContinuousAt b (x,o) := by
    have hs : Tendsto (fun z : E × V => z.2) (𝓝 (x,o)) (𝓝 o) :=
      (show ContinuousAt (fun z : E × V => z.2) (x,o) from continuous_snd.continuousAt)
    have hf : Tendsto (fun z : E × V => z.1) (𝓝 (x,o)) (𝓝 x) :=
      (show ContinuousAt (fun z : E × V => z.1) (x,o) from continuous_fst.continuousAt)
    have hec : Tendsto e.symm (𝓝 o) (𝓝 (e.symm o)) :=
      e.symm.continuousAt (e.map_source he)
    have hkc : Tendsto k (𝓝 x) (𝓝 (k x)) := hk.1
    have h₁ : ContinuousAt (fun z : E × V => e.symm z.2) (x,o) := hec.comp hs
    have h₂ : ContinuousAt (fun z : E × V => k z.1) (x,o) := hkc.comp hf
    have h₃ : ContinuousAt (fun _ : E × V => (k x)⁻¹) (x,o) := continuousAt_const
    exact (h₃.mul h₁).mul h₂
  have ho : HasFDerivAt (orbitIn V G F y y) (rho V G F y) (e (b (x,o))) := by
    rw [b0]
    exact (orbit_diff h y y (mem_chart_source F y)).hasFDerivAt
  have d : HasFDerivAt (fun z => c (b z • y))
      ((rho V G F y).comp (jet V k x)) (x,o) := by
    apply (ho.comp (x,o) hd).congr_of_eventuallyEq
    have hs : b (x,o) ∈ e.source := by rw [b0]; exact he
    filter_upwards [hb (e.open_source.mem_nhds hs)] with z hz
    change c (b z • y) = c (e.symm (e (b z)) • y)
    rw [e.left_inv hz]
  have ie : HasFDerivAt (fun t : E => t) (ContinuousLinearMap.id ℂ E) x :=
    (ContinuousLinearMap.id ℂ E).hasFDerivAt
  have iv : HasFDerivAt (fun t : V => t) (ContinuousLinearMap.id ℂ V) o :=
    (ContinuousLinearMap.id ℂ V).hasFDerivAt
  have ce : HasFDerivAt (fun _ : V => x) (0 : V →L[ℂ] E) o := by
    apply hasFDerivAt_const
  have cv : HasFDerivAt (fun _ : E => o) (0 : E →L[ℂ] V) x := by
    apply hasFDerivAt_const
  have dh := d.comp x (ie.prodMk cv)
  have base : motion F k x y v = rho V G F y (jet V k x (v,0)) := by
    have ef : (fun t : E => c ((k x)⁻¹ • (k t • y))) =
        (fun z : E × V => c (b z • y)) ∘ (fun t : E => (t,o)) := by
      funext t
      change c ((k x)⁻¹ • (k t • y)) = c (((k x)⁻¹ * e.symm o * k t) • y)
      rw [e0, mul_one, mul_smul]
    change fderiv ℂ (fun t : E => c ((k x)⁻¹ • (k t • y))) x v = _
    rw [ef, dh.fderiv] <;> rfl
  let p := k x • y
  have hp : (k x)⁻¹ • p ∈ (chartAt F y).source := by
    change (k x)⁻¹ • (k x • y) ∈ (chartAt F y).source
    rw [inv_smul_smul]
    exact mem_chart_source F y
  have df : HasFDerivAt (fun z : F => c ((k x)⁻¹ • (chartAt F p).symm z))
      (back F (k x) y) (orbitIn V G F p p o) := by
    have h0 : orbitIn V G F p p o = chartAt F p p := by
      change chartAt F p (e.symm o • p) = _
      rw [e0, one_smul]
    rw [h0]
    exact (fixed_diff h (k x)⁻¹ p y hp).hasFDerivAt
  have dv : HasFDerivAt (fun r : V => c (b (x,r) • y))
      ((back F (k x) y).comp (rho V G F p)) o := by
    apply (df.comp o (orbit_diff h p p (mem_chart_source F p)).hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [orbit_near h p] with r hr
    change c (((k x)⁻¹ * e.symm r * k x) • y) =
      c ((k x)⁻¹ • (chartAt F p).symm (chartAt F p (e.symm r • p)))
    rw [(chartAt F p).left_inv hr, mul_smul, mul_smul] <;> rfl
  have vert : rho V G F y (jet V k x (0,a)) =
      back F (k x) y (rho V G F (k x • y) a) :=
    congrArg (fun L : V →L[ℂ] F => L a) ((d.comp o (ce.prodMk iv)).unique dv)
  have split : (v,a) = (v,(0 : V)) + ((0 : E),a) := by simp
  rw [split, map_add, map_add, ← base, vert]

end Transition

/-- The kernel of the action G → Aut(Y). -/
def ineffective (G Y : Type u) [Group G] [MulAction G Y] : Subgroup G where
  carrier := {g | ∀ y : Y, g • y = y}
  one_mem' := by
    intro y
    exact one_smul G y
  mul_mem' := by
    intro a b ha hb y
    rw [mul_smul, hb y, ha y]
  inv_mem' := by
    intro a ha y
    calc
      a⁻¹ • y = a⁻¹ • (a • y) := congrArg (fun p : Y => a⁻¹ • p) (ha y).symm
      _ = y := inv_smul_smul a y

theorem same_action {G Y : Type u} [Group G] [MulAction G Y] {g k : G}
    (h : g⁻¹ * k ∈ ineffective G Y) (y : Y) : g • y = k • y := by
  change ∀ p : Y, (g⁻¹ * k) • p = p at h
  calc
    g • y = g • ((g⁻¹ * k) • y) := congrArg (fun p : Y => g • p) (h y).symm
    _ = k • y := by rw [mul_smul, smul_inv_smul]

section QuotientJet

variable {E V G F Y : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y]

/-- The quotient gauge law is independent of the local lift to G and
of the representative of the Lie algebra coset. -/
theorem quotient_jet (h : ActionHol V G F Y) (K : LieCharts V G)
    {k l : E → G} {x : E} (hk : HolAt V k x) (hl : HolAt V l x)
    (hn : ∀ᶠ z in 𝓝 x, (k z)⁻¹ * l z ∈ ineffective G Y)
    (v : E) {a b : V} (hab : projectLie V G F Y a = projectLie V G F Y b) :
    projectLie V G F Y (jet V k x (v,a)) =
      projectLie V G F Y (jet V l x (v,b)) := by
  have e0 : ∀ z : Y, k x • z = l x • z := same_action hn.self_of_nhds
  have ei : ∀ z : Y, (k x)⁻¹ • z = (l x)⁻¹ • z := by
    intro z
    calc
      (k x)⁻¹ • z = (k x)⁻¹ • (l x • ((l x)⁻¹ • z)) := by rw [smul_inv_smul]
      _ = (l x)⁻¹ • z := by rw [← e0 ((l x)⁻¹ • z), inv_smul_smul]
  have ht := congrArg (includeLie V G F Y) hab
  rw [includeLie_project, includeLie_project] at ht
  apply includeLie_injective V G F Y
  rw [includeLie_project, includeLie_project]
  funext y
  have em : motion F k x y = motion F l x y := by
    have e : (fun z : E => chartAt F y ((k x)⁻¹ • (k z • y))) =ᶠ[𝓝 x]
        (fun z : E => chartAt F y ((l x)⁻¹ • (l z • y))) := by
      filter_upwards [hn] with z hz
      rw [same_action hz y, ei]
    exact e.fderiv_eq
  have eb : back F (k x) y = back F (l x) y := by
    unfold back
    rw [e0 y]
    have e : (fun z : F => chartAt F y ((k x)⁻¹ • (chartAt F (l x • y)).symm z)) =
        (fun z : F => chartAt F y ((l x)⁻¹ • (chartAt F (l x • y)).symm z)) := by
      funext z
      rw [ei]
    rw [e]
  change rho V G F y (jet V k x (v,a)) = rho V G F y (jet V l x (v,b))
  rw [jet_action h K hk, jet_action h K hl, em, eb, e0 y]
  exact congrArg (fun t => motion F l x y v + back F (l x) y t) (congrFun ht (l x • y))

end QuotientJet

section SmoothLinearAlgebra

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem real_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] {x : D} {f : D → ℂ} {g : D → W}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun s => f s • g s) x := by
  have h : ContDiffAt ℂ ∞ (fun z : ℂ × W => z.1 • z.2) (f x,g x) :=
    contDiff_fst.contDiffAt.smul contDiff_snd.contDiffAt
  exact (h.restrict_scalars ℝ).comp x (hf.prodMk hg)

theorem real_post {W : Type*} {Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z]
    [IsScalarTower ℝ ℂ Z] (L : W →ₗ[ℂ] Z) {x : D} {f : D → W}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun t => L (f t)) x := by
  have h : ContDiffAt ℂ ∞ (fun z => L z) (f x) :=
    L.toContinuousLinearMap.contDiff.contDiffAt
  exact (h.restrict_scalars ℝ).comp x hf

/-- Smoothness detected by fiber evaluations. At each induction step a
single evaluation and one linear coordinate remove one direction from
the finite-dimensional coefficient space. -/
theorem detected_smooth {M F Y W : Type u} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] (L : M →ₗ[ℂ] (Y → F)) (hL : Function.Injective L)
    (f : D → M) (x : D) (hf : ∀ y, ContDiffAt ℝ ∞ (fun z => L (f z) y) x)
    (r : M →ₗ[ℂ] W) : ContDiffAt ℝ ∞ (fun z => r (f z)) x := by
  classical
  suffices aux : ∀ n : ℕ, ∀ U : Submodule ℂ M, Module.finrank ℂ U < n →
      ∀ a : D → M, (∀ z, a z ∈ U) →
      (∀ y, ContDiffAt ℝ ∞ (fun z => L (a z) y) x) →
      ContDiffAt ℝ ∞ (fun z => r (a z)) x by
    exact aux _ ⊤ (Nat.lt_succ_self _) f (fun _ => Submodule.mem_top) hf
  intro n
  induction n with
  | zero =>
    intro U hn
    exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    intro U hn a ha hs
    by_cases hz : ∀ t, a t = 0
    · simp only [hz, map_zero]
      exact contDiffAt_const
    obtain ⟨t,ht⟩ := not_forall.mp hz
    have he : ∃ y, L (a t) y ≠ 0 := by
      by_contra h
      apply ht
      apply hL
      rw [map_zero]
      funext y
      by_contra h'
      exact h ⟨y,h'⟩
    obtain ⟨y,hy⟩ := he
    let B := Module.Free.chooseBasis ℂ F
    have hi : ∃ i, B.coord i (L (a t) y) ≠ 0 := by
      by_contra h
      apply hy
      apply B.repr.injective
      rw [map_zero]
      apply Finsupp.ext
      intro i
      by_contra h'
      exact h ⟨i,h'⟩
    obtain ⟨i,hi⟩ := hi
    let q : F →ₗ[ℂ] ℂ := (B.coord i (L (a t) y))⁻¹ • B.coord i
    let e : M →ₗ[ℂ] ℂ :=
      { toFun := fun m => q (L m y)
        map_add' := by
          intro b c
          simp only [map_add, Pi.add_apply]
        map_smul' := by
          intro b c
          simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
    have et : e (a t) = 1 := by
      change (B.coord i (L (a t) y))⁻¹ * B.coord i (L (a t) y) = 1
      exact inv_mul_cancel₀ hi
    let U' := U ⊓ LinearMap.ker e
    have hlt : U' < U := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro h
      have he0 : e (a t) = 0 := (h (ha t)).2
      exact one_ne_zero (et.symm.trans he0)
    have hdrop : Module.finrank ℂ U' < Module.finrank ℂ U := by
      apply lt_of_not_ge
      intro hge
      exact (ne_of_lt hlt) (Submodule.eq_of_le_of_finrank_le (le_of_lt hlt) hge)
    have hdim : Module.finrank ℂ U' < n :=
      Nat.lt_of_lt_of_le hdrop (Nat.le_of_lt_succ hn)
    let b := fun z => a z - e (a z) • a t
    have hm : ∀ z, b z ∈ U' := by
      intro z
      refine ⟨U.sub_mem (ha z) (U.smul_mem _ (ha t)), ?_⟩
      change e (a z - e (a z) • a t) = 0
      rw [map_sub, map_smul, et, smul_eq_mul, mul_one, sub_self]
    have hd : ContDiffAt ℝ ∞ (fun z => e (a z)) x := real_post q (hs y)
    have hb : ∀ p, ContDiffAt ℝ ∞ (fun z => L (b z) p) x := by
      intro p
      simp only [b, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
      exact (hs p).sub (real_smul hd contDiffAt_const)
    have hrec := ih U' hdim b hm hb
    have eq : (fun z => r (a z)) = (fun z => r (b z) + e (a z) • r (a t)) := by
      funext z
      simp only [b, map_sub, map_smul, sub_add_cancel]
    rw [eq]
    exact hrec.add (real_smul hd contDiffAt_const)

end SmoothLinearAlgebra

section Weights

variable {S E : Type u} {ι : Type w} [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [ChartedSpace E S]

/-- Smooth partition weights in the parameter convention used by Forms. -/
structure Weights (U : Domains S ι) (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [ChartedSpace E S] where
  val : ι → S → ℂ
  smooth : ∀ i (b : E → S) x, Test b x → ContDiffAt ℝ ∞ (fun z => val i (b z)) x
  nearby : ∀ s, ∃ t : Finset ι, ∀ᶠ z in 𝓝 s, ∀ i, val i z ≠ 0 → i ∈ t
  outside : ∀ i s, s ∉ U.dom i → ∀ᶠ z in 𝓝 s, val i z = 0
  total : ∀ s (t : Finset ι), (∀ i, val i s ≠ 0 → i ∈ t) →
    (∑ i ∈ t, val i s) = 1

variable {U : Domains S ι}

theorem weights_exist [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ S]
    [T2Space S] [SigmaCompactSpace S] (cover : ∀ s : S, ∃ i, s ∈ U.dom i) :
    Nonempty (Weights U E) := by
  classical
  have hu : (univ : Set S) ⊆ ⋃ i, U.dom i := by
    intro s _
    exact mem_iUnion.mpr (cover s)
  have hu' : ∀ s ∈ (univ : Set S), ∃ i, s ∈ U.dom i := fun s _ => cover s
  obtain ⟨p,hp⟩ : ∃ p : SmoothPartitionOfUnity ι 𝓘(ℝ,E) S univ,
      p.IsSubordinate U.dom := by
    apply SmoothPartitionOfUnity.exists_isSubordinate
    all_goals first | exact isClosed_univ | exact U.opens | exact hu | exact hu'
  have pl : LocallyFinite (fun i => Function.support (p i)) := by
    first
    | exact p.locallyFinite
    | exact p.toPartitionOfUnity.locallyFinite
  have ps : ∀ s : S, (∑ᶠ i, p i s) = 1 := by
    intro s
    first
    | exact p.sum_eq_one (mem_univ s)
    | exact p.toPartitionOfUnity.sum_eq_one (mem_univ s)
    | exact p.toPartitionOfUnity.sum_eq_one' s (mem_univ s)
  refine ⟨⟨fun i s => (p i s : ℂ), ?_, ?_, ?_, ?_⟩⟩
  · intro i b x hb
    have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (p i) := (p i).contMDiff
    have hd : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun z => p i (b z)) x :=
      (hi (b x)).comp x hb.realSmooth
    have hr : ContDiffAt ℝ ∞ (fun z => p i (b z)) x :=
      contMDiffAt_iff_contDiffAt.mp hd
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hr
  · intro s
    obtain ⟨o,ho,hfin⟩ := pl s
    refine ⟨hfin.toFinset, ?_⟩
    filter_upwards [ho] with z hz
    intro i hi
    have hn : p i z ≠ 0 := by
      intro h0
      exact hi (by rw [h0, Complex.ofReal_zero])
    rw [hfin.mem_toFinset]
    first | exact ⟨z,hn,hz⟩ | exact ⟨z,hz,hn⟩
  · intro i s hs
    have hn : s ∈ (closure (Function.support (p i)))ᶜ :=
      fun h0 => hs (hp i h0)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with z hz
    have h0 : p i z = 0 := by
      by_contra hne
      exact hz (subset_closure (show z ∈ Function.support (p i) from hne))
    rw [h0, Complex.ofReal_zero]
  · intro s t ht
    have e : (∑ᶠ i, p i s) = ∑ i ∈ t, p i s := by
      apply finsum_eq_sum_of_support_subset
      intro i hi
      apply ht i
      intro hz
      exact hi (Complex.ofReal_eq_zero.mp hz)
    have es := e.symm.trans (ps s)
    rw [← Complex.ofReal_sum, es, Complex.ofReal_one]

theorem Weights.active (w : Weights U E) (s : S) :
    ∃ t : Finset ι, (∀ i, w.val i s ≠ 0 → i ∈ t) ∧
      (∀ i ∈ t, s ∈ U.dom i) ∧ (∑ i ∈ t, w.val i s) = 1 := by
  classical
  obtain ⟨t,ht⟩ := w.nearby s
  let a := t.filter (fun i => w.val i s ≠ 0)
  have ha : ∀ i, w.val i s ≠ 0 → i ∈ a := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨ht.self_of_nhds i hi,hi⟩
  refine ⟨a,ha,?_,w.total s a ha⟩
  intro i hi
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 ((w.outside i s hn).self_of_nhds)

end Weights

/-- Closure under complex affine combinations in coefficient coordinates. -/
def HasLines {A : Type*} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (x : A → M) : Prop :=
  ∀ a b (t : ℂ), ∃ c, x c = x a + t • (x b - x a)

/-- Preservation of the affine combination law in the two sets of charts. -/
def ChartAffine {A : Type*} {B : Type*} {M : Type*} {N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : A → B) (x : A → M) (y : B → N) : Prop :=
  ∀ a b c (t : ℂ), x c = x a + t • (x b - x a) →
    y (f c) = y (f a) + t • (y (f b) - y (f a))

theorem quotient_equivalence {A : Type*} {B : Type*} (f : A → B)
    (hf : Function.Surjective f) :
    ∃ e : Quotient (Setoid.ker f) ≃ B, ∀ a, e (Quotient.mk _ a) = f a := by
  let g : Quotient (Setoid.ker f) → B := Quotient.lift f (fun _ _ h => h)
  have hi : Function.Injective g := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact Quotient.sound (show (Setoid.ker f).r a b from h)
  have hs : Function.Surjective g := by
    intro b
    obtain ⟨a,rfl⟩ := hf b
    exact ⟨Quotient.mk _ a,rfl⟩
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩,fun _ => rfl⟩

end NzLean.ComplexGeometry.Corollary236
end
