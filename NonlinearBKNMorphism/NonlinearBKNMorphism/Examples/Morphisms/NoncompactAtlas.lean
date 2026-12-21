import NonlinearBKNMorphism.Examples.Morphisms.Noncompact
import NonlinearBKNMorphism.Examples.Subfibrations.EllipticConic
import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The flat atlas of the noncompact source in Example 6.13

Over a square-torus chart, read the logarithmic fiber coordinate after
returning the base representative to the chosen sheet. Exponentiation
eliminates precisely the logarithmic periods. This realizes the quotient
by all three generators as a locally trivial bundle with fiber ℂ*.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter
open scoped Topology Manifold ContDiff
open Elliptic Translation
open scoped NonlinearBKNMorphism.Subexamples.Conic.Elliptic


theorem cover : IsAddQuotientCoveringMap πT square.lattice.toAddSubgroup :=
  Subexamples.Conic.Elliptic.covering square

abbrev sheet := Subexamples.Conic.Elliptic.atlasChart square

theorem sheet_symm (a : ℂ) : ⇑(sheet a).symm = πT :=
  Subexamples.Conic.Elliptic.atlasChart_symm square a

theorem sheet_right (a : ℂ) {s : Torus} (h : s ∈ (sheet a).source) : πT (sheet a s) = s :=
  Subexamples.Conic.Elliptic.atlasChart_right square a h

theorem sheet_left (a : ℂ) {s : ℂ} (h : s ∈ (sheet a).target) : sheet a (πT s) = s := by
  rw [← sheet_symm a]
  exact (sheet a).right_inv h

def center (s : Torus) : ℂ := (cover.surjective s).choose

theorem center_mem (s : Torus) : s ∈ (sheet (center s)).source :=
  mem_chart_source ℂ (show Subexamples.Conic.Elliptic.Base square from s)

theorem sheet_change (a s : ℂ) (hs : πT s ∈ (sheet a).source) :
    ∃ m n : ℤ, (fun t => sheet a (πT t)) =ᶠ[𝓝 s] fun t => t + (m + n * I) := by
  obtain ⟨m,n,h⟩ := PeriodPair.mem_lattice.mp
    ((same_point s (sheet a (πT s))).mp (sheet_right a hs).symm)
  let c : ℂ := m + n * I
  have hc : c = sheet a (πT s) - s := by simpa [c,square] using h
  have hπ : πT c = 0 := by rw [hc, map_sub, sheet_right a hs, sub_self]
  have hm : s + c ∈ (sheet a).target := by rw [hc, add_sub_cancel]; exact (sheet a).map_source hs
  refine ⟨m,n,?_⟩
  filter_upwards [(continuousAt_id.add (continuousAt_const (y := c)) :
    ContinuousAt (fun t : ℂ => t + c) s).eventually ((sheet a).open_target.eventually_mem hm)]
    with t ht
  have he := sheet_left a (show t + c ∈ (sheet a).target from ht)
  rwa [map_add, hπ, add_zero] at he

theorem base_manifold (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ] :
    IsManifold 𝓘(𝕜,ℂ) ∞ Torus := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ z hz
  have h : (sheet a).symm z ∈ (sheet b).source := hz.1.2
  rw [sheet_symm] at h
  obtain ⟨m,n,e⟩ := sheet_change b z h
  have hd : ContDiffAt 𝕜 ∞ (fun w => sheet b (πT w)) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq e
  change ContDiffWithinAt 𝕜 ∞ (fun w => sheet b ((sheet a).symm w)) _ z
  rw [sheet_symm]
  exact hd.contDiffWithinAt

scoped instance baseReal : IsManifold 𝓘(ℝ,ℂ) ∞ Torus := base_manifold ℝ

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

scoped instance deck_closed : IsClosed (deck q h₀ h₁ : Set (ℂ × ℂ)) := by
  change IsClosed ((Prod.fst ⁻¹' (square.lattice : Set ℂ)) ∩
    (Prod.snd ⁻¹' ((periods q h₀ h₁).lattice : Set ℂ) ∩
      {p : ℂ × ℂ | p.2.re = Real.log q * p.1.re}))
  exact (square.isClosed_lattice.preimage continuous_fst).inter
    (((periods q h₀ h₁).isClosed_lattice.preimage continuous_snd).inter
      (isClosed_eq (Complex.continuous_re.comp continuous_snd)
        (continuous_const.mul (Complex.continuous_re.comp continuous_fst))))

scoped instance sourceConnected : ConnectedSpace (Source q h₀ h₁) :=
  (QuotientAddGroup.isQuotientMap_mk (deck q h₀ h₁)).surjective.connectedSpace
    (QuotientAddGroup.isQuotientMap_mk (deck q h₀ h₁)).continuous

theorem projection_continuous : Continuous (projection q h₀ h₁) := by
  apply (QuotientAddGroup.isQuotientMap_mk (deck q h₀ h₁)).continuous_iff.mpr
  exact cover.continuous.comp continuous_fst

/-- Return from the current representative to the sheet centered at a. -/
def adjusted (a : ℂ) (p : ℂ × ℂ) : ℂ :=
  p.2 + (Real.log q * ((sheet a (πT p.1)).re - p.1.re) : ℝ)

theorem adjusted_period (a : ℂ) {p r : ℂ × ℂ} (he : point q h₀ h₁ p = point q h₀ h₁ r) :
    Complex.exp (adjusted q a p) = Complex.exp (adjusted q a r) := by
  have hd := (same q h₀ h₁ _ _).mp he
  have hπ := (same_point p.1 r.1).mpr hd.1
  obtain ⟨m,n,k,hs,hw⟩ := (deck_iff q h₀ h₁ _).mp hd
  change r.1 - p.1 = _ at hs
  change r.2 - p.2 = _ at hw
  have ht : r.1.re - p.1.re = m := by simpa using congrArg Complex.re hs
  symm
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨k,?_⟩
  unfold adjusted
  rw [hπ, sub_eq_iff_eq_add.mp hw, sub_eq_iff_eq_add.mp ht]
  push_cast
  ring

def fiber (a : ℂ) : Source q h₀ h₁ → ℂ :=
  Quotient.lift (fun p => Complex.exp (adjusted q a p))
    (fun _ _ h => adjusted_period q h₀ h₁ a (Quotient.sound h))

theorem fiber_ne (a : ℂ) (x : Source q h₀ h₁) : fiber q h₀ h₁ a x ≠ 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ p => exact Complex.exp_ne_zero (adjusted q a p)

theorem fiber_continuous (a : ℂ) :
    ContinuousOn (fiber q h₀ h₁ a) (projection q h₀ h₁ ⁻¹' (sheet a).source) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (deck q h₀ h₁)).continuousOn_isOpen_iff
    ((sheet a).open_source.preimage (projection_continuous q h₀ h₁))]
  change ContinuousOn (fun p => Complex.exp (adjusted q a p))
    {p : ℂ × ℂ | πT p.1 ∈ (sheet a).source}
  have h : ContinuousOn (fun p : ℂ × ℂ => sheet a (πT p.1))
      {p : ℂ × ℂ | πT p.1 ∈ (sheet a).source} :=
    (sheet a).continuousOn.comp (cover.continuous.comp continuous_fst).continuousOn fun _ h => h
  unfold adjusted
  exact Complex.continuous_exp.comp_continuousOn (continuous_snd.continuousOn.add
    (Complex.continuous_ofReal.comp_continuousOn (continuous_const.continuousOn.mul
      ((Complex.continuous_re.comp_continuousOn h).sub
        (Complex.continuous_re.comp continuous_fst).continuousOn))))

/-- Exponentiating the fiber logarithm identifies exactly its remaining
periods over a fixed lift of the base. -/
theorem point_same_exp (s w v : ℂ) (he : Complex.exp w = Complex.exp v) :
    point q h₀ h₁ (s,w) = point q h₀ h₁ (s,v) := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he.symm
  rw [same, deck_iff]
  refine ⟨0,0,n, by simp, ?_⟩
  simp [hn]

theorem adjusted_point (a : ℂ) (p : ℂ × ℂ) (h : πT p.1 ∈ (sheet a).source) :
    point q h₀ h₁ (sheet a (πT p.1), adjusted q a p) = point q h₀ h₁ p := by
  obtain ⟨m,n,e⟩ := PeriodPair.mem_lattice.mp
    ((same_point p.1 (sheet a (πT p.1))).mp (sheet_right a h).symm)
  have he : sheet a (πT p.1) - p.1 = m + n * I := by simpa [square] using e.symm
  have hr : (sheet a (πT p.1)).re - p.1.re = m := by simpa using congrArg Complex.re he
  symm
  rw [same,deck_iff]
  exact ⟨m,n,0,he,by simp [adjusted, hr, mul_comm]⟩

def read (a : ℂ) (x : Source q h₀ h₁) : ℂ × ℂ :=
  (sheet a (projection q h₀ h₁ x),fiber q h₀ h₁ a x)

def write (p : ℂ × ℂ) : Source q h₀ h₁ := point q h₀ h₁ (p.1, Complex.log p.2)

theorem write_continuous {p : ℂ × ℂ} (hp : p.2 ≠ 0) : ContinuousAt (write q h₀ h₁) p := by
  let w := Complex.log p.2
  have hw : Complex.exp w = p.2 := Complex.exp_log hp
  have hb : ContinuousAt (branch w) p.2 := by simpa only [hw] using (branch_deriv w).continuousAt
  have hc : Continuous (point q h₀ h₁) := (QuotientAddGroup.isQuotientMap_mk _).continuous
  have ha : ContinuousAt (fun t : ℂ × ℂ => point q h₀ h₁ (t.1, branch w t.2)) p :=
    hc.continuousAt.comp (continuousAt_fst.prodMk_nhds (hb.comp continuousAt_snd))
  apply ha.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (isOpen_ne.eventually_mem hp)] with t ht
  apply point_same_exp
  rw [branch, Complex.exp_add, Complex.exp_log (div_ne_zero ht (Complex.exp_ne_zero w)),
    mul_div_cancel₀ _ (Complex.exp_ne_zero w), Complex.exp_log ht]

theorem write_read (a : ℂ) {x : Source q h₀ h₁}
    (hx : projection q h₀ h₁ x ∈ (sheet a).source) :
    write q h₀ h₁ (read q h₀ h₁ a x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ p =>
    exact (point_same_exp q h₀ h₁ _ _ (adjusted q a p)
      (Complex.exp_log (Complex.exp_ne_zero _))).trans (adjusted_point q h₀ h₁ a p hx)

theorem read_write (a : ℂ) {p : ℂ × ℂ} (hs : p.1 ∈ (sheet a).target) (hz : p.2 ≠ 0) :
    read q h₀ h₁ a (write q h₀ h₁ p) = p := by
  change (sheet a (πT p.1), Complex.exp (adjusted q a (p.1,Complex.log p.2))) = p
  simp [adjusted,sheet_left a hs,Complex.exp_log hz]

def chart (a : ℂ) : OpenPartialHomeomorph (Source q h₀ h₁) (ℂ × ℂ) where
  source := projection q h₀ h₁ ⁻¹' (sheet a).source
  target := (sheet a).target ×ˢ {z : ℂ | z ≠ 0}
  toFun := read q h₀ h₁ a
  invFun := write q h₀ h₁
  map_source' x hx := ⟨(sheet a).map_source hx, fiber_ne q h₀ h₁ a x⟩
  map_target' p hp := by
    change πT p.1 ∈ (sheet a).source
    rw [← sheet_symm a]
    exact (sheet a).map_target hp.1
  left_inv' _ hx := write_read q h₀ h₁ a hx
  right_inv' _ hp := read_write q h₀ h₁ a hp.1 hp.2
  open_source := (sheet a).open_source.preimage (projection_continuous q h₀ h₁)
  open_target := (sheet a).open_target.prod isOpen_ne
  continuousOn_toFun :=
    ((sheet a).continuousOn.comp (projection_continuous q h₀ h₁).continuousOn
      fun _ h => h).prodMk (fiber_continuous q h₀ h₁ a)
  continuousOn_invFun _ hp := (write_continuous q h₀ h₁ hp.2).continuousWithinAt

abbrev Punctured := {z : ℂ // z ≠ 0}

/-- Flat local trivializations with the entire punctured plane as fiber. -/
def trivialization (a : ℂ) :
    OpenPartialHomeomorph (Source q h₀ h₁) (Torus × Punctured) where
  source := projection q h₀ h₁ ⁻¹' (sheet a).source
  target := (sheet a).source ×ˢ Set.univ
  toFun x := (projection q h₀ h₁ x, ⟨fiber q h₀ h₁ a x, fiber_ne q h₀ h₁ a x⟩)
  invFun t := write q h₀ h₁ (sheet a t.1,t.2.val)
  map_source' _ hx := ⟨hx,Set.mem_univ _⟩
  map_target' t ht := by
    change πT (sheet a t.1) ∈ (sheet a).source
    rw [sheet_right a ht.1]
    exact ht.1
  left_inv' _ hx := write_read q h₀ h₁ a hx
  right_inv' t ht := by
    refine Prod.ext (sheet_right a ht.1) (Subtype.ext ?_)
    exact congrArg Prod.snd (read_write q h₀ h₁ a (p := (sheet a t.1,t.2.val))
      ((sheet a).map_source ht.1) t.2.property)
  open_source := (sheet a).open_source.preimage (projection_continuous q h₀ h₁)
  open_target := (sheet a).open_source.prod isOpen_univ
  continuousOn_toFun := (projection_continuous q h₀ h₁).continuousOn.prodMk
    (by
      apply (Topology.IsInducing.subtypeVal (t := {z : ℂ | z ≠ 0})).continuousOn_iff.mpr
      exact fiber_continuous q h₀ h₁ a)
  continuousOn_invFun t ht :=
    ((write_continuous q h₀ h₁ (p := (sheet a t.1,t.2.val)) t.2.property).comp
      (f := fun u : Torus × Punctured => (sheet a u.1,u.2.val))
      (((sheet a).continuousAt ht.1).comp continuousAt_fst |>.prodMk_nhds
        (continuousAt_subtype_val.comp continuousAt_snd))).continuousWithinAt

theorem locally_trivial (s : Torus) :
    ∃ U : Set Torus, IsOpen U ∧ s ∈ U ∧
      ∃ e : OpenPartialHomeomorph (Source q h₀ h₁) (Torus × Punctured),
        e.source = projection q h₀ h₁ ⁻¹' U ∧ e.target = U ×ˢ Set.univ ∧
        ∀ x ∈ e.source, (e x).1 = projection q h₀ h₁ x :=
  ⟨_,(sheet (center s)).open_source,center_mem s,trivialization q h₀ h₁ (center s),
    rfl,rfl,fun _ _ => rfl⟩

/-- The monodromy on the punctured plane. -/
def change (m n : ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + (m + n * I), (q : ℂ) ^ m * p.2)

theorem read_write_change (a : ℂ) {p : ℂ × ℂ} (hs : πT p.1 ∈ (sheet a).source) (hz : p.2 ≠ 0) :
    ∃ m n : ℤ, read q h₀ h₁ a ∘ write q h₀ h₁ =ᶠ[𝓝 p] change q m n := by
  obtain ⟨m,n,e⟩ := sheet_change a _ hs
  refine ⟨m,n,?_⟩
  filter_upwards [continuousAt_fst.eventually e, continuousAt_snd.eventually
    (isOpen_ne.eventually_mem hz)] with t ht ht'
  change (sheet a (πT t.1), Complex.exp (adjusted q a (t.1,Complex.log t.2))) = change q m n t
  have he : sheet a (πT t.1) = t.1 + (m + n * I) := ht
  have hm : (((Real.log q) * ((sheet a (πT t.1)).re - t.1.re) : ℝ) : ℂ) =
      ↑m * (Real.log q : ℂ) := by simp [he,mul_comm]
  unfold adjusted change
  simp only [he,Complex.exp_add,Complex.exp_log ht']
  have ht'' : Complex.exp (((Real.log q * ((t.1 + (m + n * I)).re - t.1.re) : ℝ) : ℂ)) =
      (q : ℂ) ^ m := by
    rw [← he, hm, Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log h₀]
  rw [ht'',mul_comm t.2]

scoped instance sourceCharts : ChartedSpace (ℂ × ℂ) (Source q h₀ h₁) where
  atlas := Set.range (chart q h₀ h₁)
  chartAt x := chart q h₀ h₁ (center (projection q h₀ h₁ x))
  mem_chart_source _ := center_mem _
  chart_mem_atlas _ := Set.mem_range_self _

theorem source_manifold (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] :
    IsManifold 𝓘(𝕜,ℂ × ℂ) ∞ (Source q h₀ h₁) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ p hp
  have hu : πT p.1 ∈ (sheet b).source := hp.1.2
  have hv : p.2 ≠ 0 := hp.1.1.2
  obtain ⟨m,n,e⟩ := read_write_change q h₀ h₁ b hu hv
  have hc : ContDiffAt 𝕜 ∞ (change q m n) p :=
    (contDiffAt_fst.add contDiffAt_const).prodMk (contDiffAt_const.mul contDiffAt_snd)
  exact (hc.congr_of_eventuallyEq e).contDiffWithinAt

scoped instance sourceComplex : IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Source q h₀ h₁) :=
  source_manifold q h₀ h₁ ℂ

scoped instance sourceReal : IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ (Source q h₀ h₁) :=
  source_manifold q h₀ h₁ ℝ

theorem projection_surjective : Function.Surjective (projection q h₀ h₁) :=
  fun s => ⟨point q h₀ h₁ (center s,0), (cover.surjective s).choose_spec⟩

theorem projection_rep (x : Source q h₀ h₁) :
    chartAt ℂ (projection q h₀ h₁ x) ∘ projection q h₀ h₁ ∘
        (chartAt (ℂ × ℂ) x).symm =ᶠ[𝓝 (chartAt (ℂ × ℂ) x x)] Prod.fst := by
  let c := chartAt (ℂ × ℂ) x
  filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ x))] with t ht
  exact sheet_left (center (projection q h₀ h₁ x)) ht.1

theorem projection_smooth (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ] :
    ContMDiff 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ) ∞ (projection q h₀ h₁) := by
  intro x
  apply contMDiffAt_iff.mpr
  exact ⟨(projection_continuous q h₀ h₁).continuousAt,
    (contDiffAt_fst.congr_of_eventuallyEq (projection_rep q h₀ h₁ x)).contDiffWithinAt⟩

theorem projection_derivative (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (x : Source q h₀ h₁) (v : ℂ × ℂ) :
    mfderiv 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ) (projection q h₀ h₁) x v = v.1 := by
  unfold mfderiv
  rw [ite_eq_left ((projection_smooth q h₀ h₁ 𝕜 x).mdifferentiableAt (by simp))]
  let f := chartAt ℂ (projection q h₀ h₁ x) ∘ projection q h₀ h₁ ∘ (chartAt (ℂ × ℂ) x).symm
  change fderivWithin 𝕜 f (Set.range (id : ℂ × ℂ → ℂ × ℂ)) (chartAt (ℂ × ℂ) x x) v = _
  rw [Set.range_id,fderivWithin_univ,(projection_rep q h₀ h₁ x).fderiv_eq]
  exact DFunLike.congr_fun ((ContinuousLinearMap.fst 𝕜 ℂ ℂ).hasFDerivAt.fderiv) v

theorem change_deriv (m n : ℤ) (t v : ℂ × ℂ) :
    fderiv ℝ (change q m n) t v = (v.1,(q : ℂ) ^ m * v.2) := by
  let L := ContinuousLinearMap.fst ℝ ℂ ℂ
  let M := ContinuousLinearMap.snd ℝ ℂ ℂ
  have h := (L.hasFDerivAt (x := t) |>.add_const ((m : ℂ) + n * I)).prodMk
    ((M.hasFDerivAt (x := t)).const_mul ((q : ℂ) ^ m))
  exact DFunLike.congr_fun h.fderiv v

/-- Transition derivatives are diagonal on the whole overlap. -/
theorem chart_derivative (a : ℂ) (x : Source q h₀ h₁)
    (hx : x ∈ (chart q h₀ h₁ a).source) :
    ∃ m : ℤ, ∀ v : ℂ × ℂ, mfderiv 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ × ℂ) (chart q h₀ h₁ a) x v =
      (v.1,(q : ℂ) ^ m * v.2) := by
  let c := chartAt (ℂ × ℂ) x
  have ht : c x ∈ c.target := c.map_source (mem_chart_source _ _)
  have hs : πT (c x).1 ∈ (sheet a).source := by
    change c.symm (c x) ∈ (chart q h₀ h₁ a).source
    rw [c.left_inv (mem_chart_source _ _)]
    exact hx
  obtain ⟨m,n,he⟩ := read_write_change q h₀ h₁ a hs ht.2
  have hd : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ × ℂ) ∞ (chart q h₀ h₁ a) x :=
    contMDiffAt_iff.mpr ⟨(chart q h₀ h₁ a).continuousAt hx,
      ((show ContDiffAt ℝ ∞ (change q m n) (c x) from
        (contDiffAt_fst.add contDiffAt_const).prodMk
          (contDiffAt_const.mul contDiffAt_snd)).congr_of_eventuallyEq he).contDiffWithinAt⟩
  refine ⟨m,fun v => ?_⟩
  unfold mfderiv
  rw [ite_eq_left (hd.mdifferentiableAt (by simp))]
  change fderivWithin ℝ (read q h₀ h₁ a ∘ write q h₀ h₁)
    (Set.range (id : ℂ × ℂ → ℂ × ℂ)) (c x) v = _
  rw [Set.range_id,fderivWithin_univ,he.fderiv_eq,change_deriv]

local notation "R" => 𝓘(ℝ, ℂ × ℂ)
local notation "T" => TangentBundle R (Source q h₀ h₁)

private def vertical (p : T) : T := ⟨p.1,(0,(show ℂ × ℂ from p.2).2)⟩

private theorem vertical_smooth : ContMDiff ((R).prod R) ((R).prod R) ∞ (vertical q h₀ h₁) := by
  intro p
  let e := trivializationAt (ℂ × ℂ) (TangentSpace R) p.1
  have hid : ContMDiffAt ((R).prod R) ((R).prod R) ∞ (id : T → T) p := contMDiffAt_id
  obtain ⟨hπ,hv⟩ := Bundle.contMDiffAt_totalSpace_iff.mp hid
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨hπ,?_⟩
  let L := (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let A := (ContinuousLinearMap.inr ℝ ℂ ℂ).comp L
  have hA : ContMDiffAt ((R).prod R) R ∞ (fun t : T => A (e t).2) p :=
    (contMDiffAt_iff_contDiffAt.mpr A.contDiff.contDiffAt).comp p hv
  apply hA.congr_of_eventuallyEq
  let c := chartAt (ℂ × ℂ) p.1
  have hp : ContinuousAt (fun t : T => t.1) p := hπ.continuousAt
  filter_upwards [hp.eventually (c.open_source.eventually_mem (mem_chart_source _ _))] with t ht
  have eq (u : T) (hu : u.1 = t.1) :
      (e u).2 = mfderiv R R c u.1 u.2 := by
    have hh : MDifferentiableAt R R c u.1 :=
      ((contMDiffOn_chart (I := R) (x := p.1) (n := ∞)).contMDiffAt
        (c.open_source.mem_nhds (hu.symm ▸ ht))).mdifferentiableAt (by simp)
    unfold e
    rw [TangentBundle.trivializationAt_apply, mfderiv, ite_eq_left hh]
    rfl
  obtain ⟨m,hm⟩ := chart_derivative q h₀ h₁ (center (projection q h₀ h₁ p.1)) t.1 ht
  change (e (vertical q h₀ h₁ t)).2 = A (e t).2
  rw [eq (vertical q h₀ h₁ t) rfl, eq t rfl]
  let v : ℂ × ℂ := t.2
  exact (hm (0,v.2)).trans (congrArg A (hm v).symm)

/-- The flat horizontal lift of the source, with a smooth vertical projector
on the tangent bundle of the quotient. -/
def connection : Sections.RealConnection ℂ ℂ (projection q h₀ h₁) where
  smoothProjection := projection_smooth q h₀ h₁ ℝ
  lift _ := LinearMap.inl ℝ ℂ ℂ
  right x b := projection_derivative q h₀ h₁ ℝ x (b,0)
  smooth := by
    convert vertical_smooth q h₀ h₁ using 1
    funext p
    let v : ℂ × ℂ := p.2
    have he : (NzLean.DifferentialGeometry.Bundle214.bundleD (B := ℂ) (V := ℂ)
        (projection q h₀ h₁) p.1 p.2 : ℂ) = v.1 := projection_derivative q h₀ h₁ ℝ p.1 v
    apply congrArg (fun w : ℂ × ℂ => (⟨p.1,w⟩ : T))
    change v - ((NzLean.DifferentialGeometry.Bundle214.bundleD (B := ℂ) (V := ℂ)
        (projection q h₀ h₁) p.1 p.2 : ℂ),0) = (0,v.2)
    rw [he]
    exact Prod.ext (sub_self v.1) (sub_zero v.2)

open Coupling.Global VectorField

theorem base_axis (r : Torus) (b : ℂ) {s : Torus} (hs : s ∈ (chartAt ℂ r).source) :
    baseAxis r b s = b := by
  let c := chartAt ℂ r
  let a := c s
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ,ℂ)) (x := r) (n := ∞)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hs))
  change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm a b : ℂ) = b
  unfold mfderiv
  rw [ite_eq_left (hc.mdifferentiableAt (by simp))]
  have hm : πT a ∈ (sheet (center (πT a))).source := center_mem _
  obtain ⟨m,n,ht⟩ := sheet_change _ _ hm
  change fderivWithin ℝ (fun w => sheet (center (c.symm a)) (c.symm w))
    (Set.range (id : ℂ → ℂ)) a b = _
  have hk : ⇑c.symm = πT := sheet_symm (center r)
  rw [hk,Set.range_id,fderivWithin_univ,ht.fderiv_eq]
  exact DFunLike.congr_fun (((hasFDerivAt_id (𝕜 := ℝ) a).add_const
    ((m : ℂ) + n * I)).fderiv) b

private def fixed (a : ℂ) (p : ℂ × ℂ) : TangentSpace R p := (a,0)

private theorem horizontal_pullback (r : Torus) (a : ℂ) (x : Source q h₀ h₁)
    (hx : projection q h₀ h₁ x ∈ (chartAt ℂ r).source) :
    mpullback R R (extChartAt R x) (fixed a) =ᶠ[𝓝 x]
      horizontalAxis (connection q h₀ h₁) r a := by
  filter_upwards [(chartAt (ℂ × ℂ) x).open_source.eventually_mem (mem_chart_source _ x),
    (projection_continuous q h₀ h₁).continuousAt.eventually
      ((chartAt ℂ r).open_source.eventually_mem hx)] with y hy hπ
  have he := isInvertible_mfderiv_extChartAt (I := R) (x := x) (y := y) (by rwa [extChartAt_source])
  apply he.inverse_apply_eq.mpr
  obtain ⟨m,hm⟩ := chart_derivative q h₀ h₁ (center (projection q h₀ h₁ x)) y hy
  unfold horizontalAxis
  rw [base_axis r a hπ]
  exact ((hm (a,0)).trans (by simp [fixed]; rfl)).symm

/-- The horizontal lifts of coordinate directions commute on the quotient. -/
theorem curvature_zero (r : Torus) (x : Source q h₀ h₁)
    (hx : projection q h₀ h₁ x ∈ (chartAt ℂ r).source) (a b : ℂ) :
    curvatureAxis (connection q h₀ h₁) r a b x = 0 := by
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold R (minSmoothness ℝ 2) (Source q h₀ h₁) := by rw [hmin]; infer_instance
  have hd (v : ℂ) : MDifferentiableAt R ((R).prod R)
      (fun z => (⟨z,fixed v z⟩ : TangentBundle R (ℂ × ℂ))) (extChartAt R x x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  have h := mpullback_mlieBracket (I := R) (I' := R) (f := ⇑(extChartAt R x))
    (x₀ := x) (V := fixed a) (W := fixed b) (hd a) (hd b)
    (contMDiffAt_extChartAt (n := ∞)) (by rw [hmin]; simp)
  have he := h.trans ((horizontal_pullback q h₀ h₁ r a x hx).mlieBracket_vectorField_eq
    (horizontal_pullback q h₀ h₁ r b x hx))
  have hb : mlieBracket R (fixed a) (fixed b) = 0 := by
    change mlieBracketWithin R (fixed a) (fixed b) Set.univ = _
    rw [mlieBracketWithin_eq_lieBracketWithin]
    change lieBracketWithin ℝ (fun _ : ℂ × ℂ => (a,(0 : ℂ))) (fun _ => (b,0)) Set.univ = (0 : ℂ × ℂ → ℂ × ℂ)
    rw [lieBracketWithin_univ]
    funext p
    simp [lieBracket]
  rw [hb] at he
  exact he.symm.trans (map_zero _)

end NonlinearBKNMorphism.GraphDegree.Noncompact
