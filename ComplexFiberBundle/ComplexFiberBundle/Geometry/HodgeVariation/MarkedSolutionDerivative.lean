import Mathlib.Topology.Subpath
import Mathlib.Topology.Order.Separable
import ComplexFiberBundle.Geometry.HodgeVariation.JointHiggsConnectionJets

/-!
Li–Sheng, Proposition 6.25, lines 2674–2689 and 2761, CTW25 §5.2.2.
Work on first-order deformations. For genuine marked solution families, identify the derivative in every ordinary representative. In a marked gauge
differentiate the associated connection before passing to the
character coordinate. A change of joint representative acts also
on the reduction. All formulas keep the moving (0,1) Higgs term.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation

namespace ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
set_option maxHeartbeats 2700000
variable {X : Type*} [TopologicalSpace X] {p : X} {ι : Type*}
  {A : ParallelCover X p ι}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {D : Transport X G} {K : CompactForm V G}

namespace ReducedSurface
variable (R : ReducedSurface V A D K)

/-- The symmetric Chern rate and the rate of the involution at the
marked reduction. The proof works for arbitrary smooth rates. -/
structure ReductionRate (R : ReducedSurface V A D K) where
  symm : AdForm V A D
  dP : ι → ℂ → (V →L[ℝ] V)
  smooth : ∀ i, ContDiff ℝ ∞ (dP i)
  glue : ∀ i j z, A.point i z ∈ (A.chart j).source → ∀ x,
    dP i z (adjoint V (D.go (A.turn i j z)) x) =
      adjoint V (D.go (A.turn i j z)) (dP j (A.cross i j z) x)


/-- Marked polygonal loops test the whole infinitesimal character,
not just the periods of a chosen system of generators. -/
theorem polygonal (A : ParallelCover X p ι) {x y : X} (γ : Path x y) :
    ∃ c : MarkedWalk A x y, c.path.Homotopic γ := by
  have chart_arc (i : ι) {a b : X} (δ : Path a b)
      (hδ : ∀ s, δ s ∈ (A.chart i).source) :
      ∃ c : MarkedWalk A a b, c.path.Homotopic δ := by
    have he : ∀ {u v : X} (α : Path u v),
        (∀ s, α s ∈ (A.chart i).source) →
        ((A.branch i u).symm.trans (A.branch i v)).Homotopic α := by
      intro u v α h
      exact ((Path.Homotopic.refl _).hcomp (A.extension i α h).symm).trans
        ((Path.Homotopic.trans_assoc _ _ _).symm.trans
          (((Path.Homotopic.symm_trans _).hcomp (Path.Homotopic.refl _)).trans
            (Path.Homotopic.refl_trans _)))
    have ha : a ∈ (A.chart i).source := δ.source ▸ hδ 0
    have hb : b ∈ (A.chart i).source := δ.target ▸ hδ 1
    have hpoint (z w : ℂ) :
        ∃ c : MarkedWalk A (A.point i z) (A.point i w),
          c.path = (A.branch i _).symm.trans (A.branch i _) :=
      ⟨.edge i z w,rfl⟩
    have hp := hpoint (A.chart i a) (A.chart i b)
    rw [show A.point i (A.chart i a) = a from (A.chart i).left_inv ha,
        show A.point i (A.chart i b) = b from (A.chart i).left_inv hb] at hp
    obtain ⟨c,hc⟩ := hp
    exact ⟨c,hc.symm ▸ he δ hδ⟩
  let U : Set unitInterval := {t | ∃ c : MarkedWalk A (γ 0) (γ t),
    c.path.Homotopic (γ.subpath 0 t)}
  have hl (t : unitInterval) : ∀ᶠ u in 𝓝 t, (t ∈ U ↔ u ∈ U) := by
    obtain ⟨i,hi⟩ := A.cover (γ t)
    obtain ⟨W,hW,hc,ht,hsub⟩ :=
      exists_isOpen_ordConnected_mem_subset ((A.chart i).open_source.preimage γ.continuous)
        (show t ∈ γ ⁻¹' (A.chart i).source from hi)
    have step (r s : unitInterval) (hr : r ∈ W) (hs : s ∈ W) (hu : r ∈ U) : s ∈ U := by
      have hd : ∀ v, (γ.subpath r s) v ∈ (A.chart i).source := by
        intro v
        have hv : (γ.subpath r s) v ∈ Set.range (γ.subpath r s) := ⟨v,rfl⟩
        rw [Path.range_subpath] at hv
        obtain ⟨w,hw,hv⟩ := hv
        exact hv ▸ show γ w ∈ (A.chart i).source from hsub (hc.uIcc_subset hr hs hw)
      obtain ⟨c,hc⟩ := chart_arc i (γ.subpath r s) hd
      obtain ⟨b,hb⟩ := hu
      exact ⟨.cat b c,(hb.hcomp hc).trans (Path.Homotopic.subpath_trans_subpath γ 0 r s)⟩
    filter_upwards [hW.mem_nhds ht] with u hu
    exact ⟨step t u ht hu,step u t hu ht⟩
  have ho : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun t ht => (hl t).mono fun _ he => he.mp ht
  have hn : IsOpen Uᶜ :=
    isOpen_iff_mem_nhds.mpr fun t ht => (hl t).mono fun _ he hu => ht (he.mpr hu)
  have hz : (0 : unitInterval) ∈ U := by
    refine ⟨.stay _,?_⟩
    rw [Path.subpath_self]
    exact Path.Homotopic.refl _
  have hu : U = Set.univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hn,ho⟩ ⟨_,hz⟩
  have hone : ∃ c : MarkedWalk A (γ 0) (γ 1), c.path.Homotopic (γ.subpath 0 1) :=
    show (1 : unitInterval) ∈ U from hu.symm ▸ Set.mem_univ _
  rw [Path.subpath_zero_one] at hone
  have cast_back {a b : X} (ha : a = x) (hb : b = y)
      (h : ∃ c : MarkedWalk A a b, c.path.Homotopic (γ.cast ha hb)) :
      ∃ c : MarkedWalk A x y, c.path.Homotopic γ := by
    subst a; subst b
    exact h
  exact cast_back γ.source γ.target hone

theorem evaluate_injective (A : ParallelCover X p ι) (D : Transport X G)
    {a b : CharacterTangent V p D}
    (he : evaluateCharacter V A D a.val = evaluateCharacter V A D b.val) :
    a = b := by
  apply Subtype.ext
  obtain ⟨u,hu,_,eu⟩ := a.property
  obtain ⟨v,hv,_,ev⟩ := b.property
  rw [← eu,← ev] at he ⊢
  have hz : evaluateCharacter V A D
      ((LinearMap.range (frameDifferential V (basedLoops p D))).mkQ (u - v)) = 0 := by
    rw [map_sub,map_sub,he,sub_self]
  change (LinearMap.range (testedOrbit V A D)).mkQ (sampleLoops V A (u - v)) = 0 at hz
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨w,hw⟩ := hz
  rw [← sub_eq_zero, ← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨w,?_⟩
  funext γ
  obtain ⟨c,hc⟩ := polygonal A γ
  have ht : frameDifferential V (basedLoops p D) w c.path =
      u c.path - v c.path := congrFun hw c
  rw [frameDifferential_apply, basedLoops, D.homotopy _ _ hc, hu _ _ hc, hv _ _ hc] at ht
  rw [frameDifferential_apply]
  exact ht

/-- The full derivative before taking monodromy. This is computed from
the infinitesimal tensors at a single point of the moduli space. -/
def raw (S : JointTriple R) (m : ReductionRate R) (i : ι) (z : ℂ) :
    ℂ →L[ℝ] V :=
  let J := R.surface.value i z
  let P := R.dagger i z
  let b := S.beta.coeff i z
  let q := R.phi.coeff i z
  let s := m.symm.coeff i z
  let k := complexScale V (2 * Complex.I)⁻¹
  let c := k.comp (b + P.comp b + (complexScale V Complex.I).comp s + s.comp J)
  let r := S.psi.coeff i z + k.comp (q.comp (S.nu.value i z))
  c + k.comp (r - ((m.dP i z).comp q + P.comp r))

theorem raw_apply (S : JointTriple R) (m : ReductionRate R) (i : ι) (z v : ℂ) :
    R.raw S m i z v =
      let P := R.dagger i z
      let b := S.beta.coeff i z v
      let q := R.phi.coeff i z
      let r := S.psi.coeff i z v + (2 * Complex.I)⁻¹ • q (S.nu.value i z v)
      let s := m.symm.coeff i z
      let c := (2 * Complex.I)⁻¹ • (b + P b + Complex.I • s v +
        s (R.surface.value i z v))
      c + (2 * Complex.I)⁻¹ • (r - (m.dP i z (q v) + P r)) := rfl

def induced (S : JointTriple R) (m : ReductionRate R) : AdForm V A D where
  coeff := R.raw S m
  smooth := by
    intro i
    have k : ContDiff ℝ ∞ (fun _ : ℂ => complexScale V (2 * Complex.I)⁻¹) :=
      contDiff_const
    have l : ContDiff ℝ ∞ (fun _ : ℂ => complexScale V Complex.I) := contDiff_const
    have r := (S.psi.smooth i).add (k.clm_comp
      ((R.phi.smooth i).clm_comp (S.nu.smooth i)))
    have c := k.clm_comp ((((S.beta.smooth i).add
      ((R.dagger_smooth i).clm_comp (S.beta.smooth i))).add
      (l.clm_comp (m.symm.smooth i))).add
      ((m.symm.smooth i).clm_comp (R.surface.smooth i)))
    exact c.add (k.clm_comp (r.sub (((m.smooth i).clm_comp
      (R.phi.smooth i)).add ((R.dagger_smooth i).clm_comp r))))
  glue := by
    intro i j z hj v
    simp only [raw_apply, R.surface.glue i j z hj, S.nu.glue i j z hj,
      S.beta.glue i j z hj, S.psi.glue i j z hj, R.phi.glue i j z hj,
      m.symm.glue i j z hj, map_add, map_sub, map_smul,
      R.dagger_glue i j z hj, m.glue i j z hj]
    simp only [← R.dagger_glue i j z hj, map_smul]

theorem induced_formula (S : JointTriple R) (m : ReductionRate R) :
    R.IsFullVariation S (fun i z => m.symm.coeff i z) m.dP (R.induced S m) :=
  fun _ _ _ => rfl

theorem formula_unique {S : JointTriple R} {s : ι → ℂ → ℂ → V}
    {dP : ι → ℂ → (V →L[ℝ] V)} {a b : AdForm V A D}
    (ha : R.IsFullVariation S s dP a) (hb : R.IsFullVariation S s dP b) :
    a = b := by
  have h : a.coeff = b.coeff := by
    funext i z
    exact ContinuousLinearMap.ext (fun v => (ha i z v).trans (hb i z v).symm)
  cases a
  cases b
  cases h
  rfl

/-- Change the representative before differentiating. The resulting
formula defines a global smooth form for every infinitesimal change
of marking, without a constraint on the character velocity. -/
def moved (S : JointTriple R) (m : ReductionRate R)
    (Y : AutomorphismField V A D) : AdForm V A D where
  coeff := fun i z => (R.induced S m).coeff i z + fderiv ℝ (Y.vertical.coeff i) z
  smooth := fun i => ((R.induced S m).smooth i).add
    ((Y.vertical.smooth i).fderiv_right (by simp))
  glue := by
    intro i k z hk v
    simp only [ContinuousLinearMap.add_apply, (R.induced S m).glue i k z hk,
      HiggsCurve.differential_glue Y.vertical i k z hk, map_add]

theorem moved_formula {S T : JointTriple R} (m : ReductionRate R)
    (Y : AutomorphismField V A D) (hm : R.centerCurve.Moves Y T.fields S.fields) :
    R.IsFullVariation T (R.pullSymmetricRate Y (fun i z => m.symm.coeff i z))
      (R.pullDaggerRate Y m.dP) (R.moved S m Y) := by
  intro i z v
  have he := R.induced_formula S m i z v
  have hν : T.nu.value i z v = R.centerCurve.nuOrbit Y i z v + S.nu.value i z v :=
    sub_eq_iff_eq_add.mp (hm i z v).1
  have hβ : T.beta.coeff i z v = R.centerCurve.betaOrbit Y i z v +
      S.beta.coeff i z v := sub_eq_iff_eq_add.mp (hm i z v).2.1
  have hψ : T.psi.coeff i z v = R.centerCurve.psiOrbit Y i z v +
      S.psi.coeff i z v := sub_eq_iff_eq_add.mp (hm i z v).2.2
  have hr : T.psi.coeff i z v + (2 * Complex.I)⁻¹ •
      R.phi.coeff i z (T.nu.value i z v) =
      Y.lie i (R.phi.coeff i) z v + (S.psi.coeff i z v +
        (2 * Complex.I)⁻¹ • R.phi.coeff i z (S.nu.value i z v)) := by
    have hf : R.centerCurve.psiOrbit Y i z v + (2 * Complex.I)⁻¹ •
        R.phi.coeff i z (R.centerCurve.nuOrbit Y i z v) =
        Y.lie i (R.phi.coeff i) z v := R.centerCurve.fullOrbit Y i z v
    rw [hψ, hν, map_add, smul_add, ← hf]
    abel
  have hc := HiggsCurve.recoverChern (R.dagger i z) (R.dagger_I i z)
    (R.centerCurve.chernOrbit Y i z v)
    (R.centerCurve.chernOrbit Y i z (R.surface.value i z v))
    (R.centerCurve.betaOrbit Y i z v) (R.centerCurve.betaOrbit_eq Y i z v)
  have hd : R.centerCurve.chernOrbit Y i z v + (2 * Complex.I)⁻¹ •
      (Y.lie i (R.phi.coeff i) z v -
        (R.centerCurve.daggerOrbit Y i z (R.phi.coeff i z v) +
          R.dagger i z (Y.lie i (R.phi.coeff i) z v))) = Y.du i z v :=
    R.centerCurve.flatCartan Y i z v
  rw [← hc] at hd
  dsimp only [pullSymmetricRate, pullDaggerRate]
  change (R.induced S m).coeff i z v + Y.du i z v = _
  rw [he, hβ, hr, ← hd]
  simp only [ContinuousLinearMap.add_apply, HiggsCurve.daggerOrbitMap_apply,
    map_add, smul_add, smul_sub]
  abel

/-- Ordinary tangent classes. No metric variable and no monodromy
variable is included in this quotient. -/
def orbit (T : JointTriple R) : Quotient R.centerCurve.jointSetoid :=
  R.centerCurve.jointClass T.fields

abbrev Tangent :=
  {q : Quotient R.centerCurve.jointSetoid //
    ∃ T : JointTriple R, R.Semiharmonic T.fields ∧ R.orbit T = q}

def cl (T : JointTriple R) (h : R.Semiharmonic T.fields) : R.Tangent :=
  ⟨R.orbit T, T, h, rfl⟩


section CurveJets
variable {F : ℝ → Transport X G} (C : HiggsCurve V A F)
  {R : ReducedSurface V A (F 0) K}

/-- Differentiate the gluing law of a family of adjoint forms on
the fixed marked bundle. -/
def formRate (B : ℝ → AdForm V A (F 0))
    (hs : ∀ i z, ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => (B w.1).coeff i w.2) (0,z))
    (hd : ∀ i z, DifferentiableAt ℝ (fun t => (B t).coeff i z) 0) :
    AdForm V A (F 0) where
  coeff := fun i z => deriv (fun t => (B t).coeff i z) 0
  smooth := fun i => timeSmooth (hs i)
  glue := by
    intro i j z hj v
    let w := A.cross i j z
    let u := fderiv ℝ (A.cross i j) z v
    let L := (adjoint V ((F 0).go (A.turn i j z))).restrictScalars ℝ
    have ev (b : ι) (x y : ℂ) :
        HasDerivAt (fun t => (B t).coeff b x y)
          (deriv (fun t => (B t).coeff b x) 0 y) 0 := by
      simpa using (hd b x).hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) y)
    apply (ev i z v).unique
    exact (L.hasFDerivAt.comp_hasDerivAt 0 (ev j w u)).congr_of_eventuallyEq
      (Eventually.of_forall (fun t => (B t).glue i j z hj v))

def baseRate (hc : C.HitchinThrough R) : Beltrami R.surface where
  value := fun i z => deriv (fun t => (C.surface t).value i z) 0
  smooth := fun i => timeSmooth (fun z => (hc.smooth i z).1)
  anti := by
    intro i z v
    let j := fun t => (C.surface t).value i z
    have d : HasDerivAt (fun t => j t v) (deriv j 0 v) 0 := by
      simpa using (C.surface_diff i z).hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) v)
    have eq : (fun t => j t (j t v)) = fun _ => -v :=
      funext fun t => (C.surface t).square i z v
    have h : HasDerivAt (fun t => j t (j t v))
        (deriv j 0 (j 0 v) + j 0 (deriv j 0 v)) 0 := (C.surface_diff i z).hasDerivAt.clm_apply d
    rw [eq] at h
    have e := h.unique (hasDerivAt_const (0 : ℝ) (-v))
    rw [← hc.center.1]
    rw [← add_eq_zero_iff_eq_neg]
    exact e
  glue := by
    intro i k z hk v
    let w := A.cross i k z
    let L := fderiv ℝ (A.cross i k) z
    have ev (b : ι) (x y : ℂ) :
        HasDerivAt (fun t => (C.surface t).value b x y)
          (deriv (fun t => (C.surface t).value b x) 0 y) 0 := by
      simpa using (C.surface_diff b x).hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) y)
    apply (L.hasFDerivAt.comp_hasDerivAt 0 (ev i z v)).unique
    exact (ev k w (L v)).congr_of_eventuallyEq
      (Eventually.of_forall (fun t => (C.surface t).glue i k z hk v))

def chernRate (hc : C.HitchinThrough R) : AdForm V A (F 0) :=
  formRate C.chern (fun i z => (hc.smooth i z).2.1) C.chern_diff

def phiRate (hc : C.HitchinThrough R) : AdForm V A (F 0) :=
  formRate C.phi (fun i z => (hc.smooth i z).2.2.1) C.phi_diff

def curveTriple (hc : C.HitchinThrough R) : JointTriple R where
  nu := baseRate C hc
  beta :=
    { coeff := fun i z => (complexScale V Complex.I).comp ((chernRate C hc).coeff i z) -
        ((chernRate C hc).coeff i z).comp ((C.surface 0).value i z)
      smooth := by
        intro i
        have l : ContDiff ℝ ∞ (fun _ : ℂ => complexScale V Complex.I) := contDiff_const
        exact (l.clm_comp ((chernRate C hc).smooth i)).sub
          (((chernRate C hc).smooth i).clm_comp ((C.surface 0).smooth i))
      glue := by
        intro i j z hj v
        let B := chernRate C hc
        let J := C.surface 0
        change Complex.I • B.coeff i z v - B.coeff i z (J.value i z v) =
          adjoint V ((F 0).go (A.turn i j z))
            (Complex.I • B.coeff j (A.cross i j z) (fderiv ℝ (A.cross i j) z v) -
              B.coeff j (A.cross i j z) (J.value j (A.cross i j z)
                (fderiv ℝ (A.cross i j) z v)))
        rw [B.glue i j z hj v, B.glue i j z hj (J.value i z v), J.glue i j z hj]
        simp only [map_sub,map_smul] }
  psi :=
    { coeff := fun i z => (complexScale V (2 * Complex.I)⁻¹).comp
        ((complexScale V Complex.I).comp ((phiRate C hc).coeff i z) +
          ((phiRate C hc).coeff i z).comp ((C.surface 0).value i z))
      smooth := by
        intro i
        have l : ContDiff ℝ ∞ (fun _ : ℂ => complexScale V Complex.I) := contDiff_const
        have k : ContDiff ℝ ∞ (fun _ : ℂ => complexScale V (2 * Complex.I)⁻¹) := contDiff_const
        exact k.clm_comp ((l.clm_comp ((phiRate C hc).smooth i)).add
          (((phiRate C hc).smooth i).clm_comp ((C.surface 0).smooth i)))
      glue := by
        intro i j z hj v
        let B := phiRate C hc
        let J := C.surface 0
        change (2 * Complex.I)⁻¹ • (Complex.I • B.coeff i z v + B.coeff i z (J.value i z v)) =
          adjoint V ((F 0).go (A.turn i j z))
            ((2 * Complex.I)⁻¹ • (Complex.I • B.coeff j (A.cross i j z)
              (fderiv ℝ (A.cross i j) z v) + B.coeff j (A.cross i j z)
              (J.value j (A.cross i j z) (fderiv ℝ (A.cross i j) z v))))
        rw [B.glue i j z hj v, B.glue i j z hj (J.value i z v), J.glue i j z hj]
        simp only [map_add,map_smul] }

theorem curveTriple_fields (hc : C.HitchinThrough R) :
    (curveTriple C hc).fields = C.components := rfl

end CurveJets

section CurveReduction
variable {F : ℝ → Transport X G} (C : HiggsCurve V A F)
  {R : ReducedSurface V A (F 0) K}

def metricRate (hc : C.HitchinThrough R) : R.ReductionRate where
  symm := {
    coeff := fun i z => (chernRate C hc).coeff i z +
      (C.dagger 0 i z).comp ((chernRate C hc).coeff i z)
    smooth := fun i => ((chernRate C hc).smooth i).add
      ((C.dagger_smooth 0 i).clm_comp ((chernRate C hc).smooth i))
    glue := by
      intro i j z hj v
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
        (chernRate C hc).glue i j z hj, C.dagger_glue 0 i j z hj, map_add] }
  dP := fun i z => deriv (fun t => C.dagger t i z) 0
  smooth := fun i => timeSmooth (fun z => (hc.smooth i z).2.2.2)
  glue := by
    intro i j z hj x
    let w := A.cross i j z
    let L := (adjoint V ((F 0).go (A.turn i j z))).restrictScalars ℝ
    have ev (b : ι) (u : ℂ) (y : V) :
        HasDerivAt (fun t => C.dagger t b u y) (deriv (fun t => C.dagger t b u) 0 y) 0 := by
      simpa using (C.dagger_diff b u).hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) y)
    apply (ev i z (L x)).unique
    exact (L.hasFDerivAt.comp_hasDerivAt 0 (ev j w x)).congr_of_eventuallyEq
      (Eventually.of_forall (fun t => C.dagger_glue t i j z hj x))

theorem curve_is_induced (hc : C.HitchinThrough R) :
    R.induced (curveTriple C hc) (metricRate C hc) = C.aTr := by
  apply R.formula_unique (R.induced_formula (curveTriple C hc) (metricRate C hc))
  intro i z v
  let b := (chernRate C hc).coeff i z
  have h := HiggsCurve.recoverChern (C.dagger 0 i z) (C.dagger_I 0 i z)
    (b v) (b ((C.surface 0).value i z v)) ((C.components i z).beta v) rfl
  dsimp only
  rw [← hc.center.2.2.2, ← hc.center.2.2.1, ← congrArg (fun J : SurfaceStructure A => J.value i z v) hc.center.1]
  change b v + (2 * Complex.I)⁻¹ • (C.fullHiggsVelocity i z v -
    (deriv (fun t => C.dagger t i z) 0 ((C.phi 0).coeff i z v) +
      C.dagger 0 i z (C.fullHiggsVelocity i z v))) = _
  exact congrArg (fun x => x + (2 * Complex.I)⁻¹ • (C.fullHiggsVelocity i z v -
    (deriv (fun t => C.dagger t i z) 0 ((C.phi 0).coeff i z v) +
      C.dagger 0 i z (C.fullHiggsVelocity i z v)))) h.symm

end CurveReduction

theorem stationary_iff [ConnectedSpace X] [FiniteDimensional ℝ V] (a : AdForm V A D) :
    holonomyDifferential a = 0 ↔ flatClass a = flatClass (zeroForm V A D) := by
  constructor
  · intro hd
    obtain ⟨s,hs⟩ := primitive_of_stationary a hd
    exact class_zero_of_primitive a s hs
  · intro hf
    obtain ⟨s,hs⟩ := (flatClass_eq_iff _ _).mp hf
    rw [holonomyDifferential_gauge (zeroForm V A D) a s hs]
    have hz (x y : X) (c : MarkedWalk A x y) : walkRate (zeroForm V A D) c = 0 := by
      induction c with
      | stay => rfl
      | edge i z w => simp [walkRate, increment, zeroForm]
      | cat c d hc hd => simp [walkRate, hc, hd]
    unfold holonomyDifferential
    have hu : (fun c : MarkedWalk A p p => walkRate (zeroForm V A D) c) = 0 :=
      funext (fun c => hz _ _ c)
    rw [hu, map_zero]


/-- Genuine variation in an arbitrary joint representative. The
derivatives are taken on the fields pulled back by the same
principal automorphism, before taking any monodromy quotient. -/
def computed {F : ℝ → Transport X G} (C : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (T : JointTriple R)
    (a : AdForm V A (F 0)) : Prop :=
  ∃ Y : AutomorphismField V A (F 0), C.Moves Y T.fields C.components ∧
    ∀ i z v, HasDerivAt (C.pulledExpression Y i z v) (a.coeff i z v) 0

theorem computed_iff {F : ℝ → Transport X G} (C : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (hc : C.HitchinThrough R)
    (T : JointTriple R) (a : AdForm V A (F 0)) :
    computed C T a ↔
      ∃ Y : AutomorphismField V A (F 0),
        R.centerCurve.Moves Y T.fields (curveTriple C hc).fields ∧
        R.IsFullVariation T
          (R.pullSymmetricRate Y (fun i z => (metricRate C hc).symm.coeff i z))
          (R.pullDaggerRate Y (metricRate C hc).dP) a := by
  have hA := curve_is_induced C hc
  constructor
  · rintro ⟨Y,hm,ha⟩
    have hm' : R.centerCurve.Moves Y T.fields (curveTriple C hc).fields := by
      rw [curveTriple_fields]
      exact (C.moves_at_center Y hc.center).mpr hm
    have heq : a.coeff = (R.moved (curveTriple C hc) (metricRate C hc) Y).coeff := by
      funext i z
      apply ContinuousLinearMap.ext
      intro v
      change a.coeff i z v =
        (R.induced (curveTriple C hc) (metricRate C hc)).coeff i z v + Y.du i z v
      rw [hA]
      exact ((ha i z v).unique (C.pulled_derivative Y hm i z v)).trans
        (C.variation_eq Y hm i z v)
    refine ⟨Y,hm',?_⟩
    intro i z v
    rw [heq]
    exact R.moved_formula _ _ hm' i z v
  · rintro ⟨Y,hm,h⟩
    obtain ⟨ha,_⟩ := R.pullFullVariation Y hm
      (R.induced_formula (curveTriple C hc) (metricRate C hc)) h
    rw [hA] at ha
    rw [curveTriple_fields] at hm
    have hy := (C.moves_at_center Y hc.center).mp hm
    refine ⟨Y,hy,fun i z v => ?_⟩
    rw [ha i z]
    have hd := C.pulled_derivative Y hy i z v
    rw [C.variation_eq Y hy] at hd
    exact hd

/-- The derivative is computed from the marked base field and all
group-valued holonomies, with no input on reduction rates. -/
def jointProjection {F : ℝ → Transport X G} (C : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (hc : C.HitchinThrough R) :
    R.ProductTangent :=
  ((curveTriple C hc).nu.tangent,pathTangent C.regular)

theorem computed_exists_iff {F : ℝ → Transport X G} (C : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (hc : C.HitchinThrough R)
    (T : JointTriple R) :
    R.orbit T = R.centerCurve.jointClass C.components ↔ ∃ a, computed C T a := by
  constructor
  · intro ht
    obtain ⟨Y,hY⟩ : R.centerCurve.Related T.fields C.components := Quotient.exact ht
    exact ⟨R.moved (curveTriple C hc) (metricRate C hc) Y,
      (computed_iff C hc T _).mpr ⟨Y,hY,R.moved_formula _ _ hY⟩⟩
  · rintro ⟨a,Y,hY,_⟩
    exact Quotient.sound (show R.centerCurve.Related T.fields C.components from
      ⟨Y,(C.moves_at_center Y hc.center).mpr hY⟩)

theorem project_computed [FiniteDimensional ℝ V] {F : ℝ → Transport X G}
    (C : HiggsCurve V A F) {R : ReducedSurface V A (F 0) K}
    (hc : C.HitchinThrough R) {T : JointTriple R} {a : AdForm V A (F 0)}
    (ha : computed C T a) :
    T.nu.tangent = (jointProjection C hc).1 ∧
    holonomyDifferential a = evaluateCharacter V A (F 0) (jointProjection C hc).2.val ∧
    flatClass a = flatClass C.aTr := by
  obtain ⟨Y,hm,hh⟩ := (computed_iff C hc T a).mp ha
  obtain ⟨he,hb⟩ := R.pullFullVariation Y hm
    (R.induced_formula (curveTriple C hc) (metricRate C hc)) hh
  rw [curve_is_induced] at he hb
  exact ⟨Subtype.ext (R.centerCurve.base_eq Y hm),
    (holonomyDifferential_gauge C.aTr a Y.vertical he).trans
      (holonomyDifferential_curve C.regular C.aTr C.firstCoeff_eq),hb⟩

/-- A two-way test on the full character tangent. Injectivity of
testing on marked polygonal loops is proved by subdivision above. -/
theorem exact_iff_lift [ConnectedSpace X] [FiniteDimensional ℝ V]
    {F : ℝ → Transport X G} (C : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (hc : C.HitchinThrough R)
    {T : JointTriple R} {a : AdForm V A (F 0)} (ha : computed C T a)
    (ν : TeichTangent R.surface) :
    jointProjection C hc = R.lift ν ↔
      T.nu.tangent = ν ∧ flatClass a = flatClass (zeroForm V A (F 0)) := by
  obtain ⟨hb,hh,_⟩ := project_computed C hc ha
  rw [hb,← stationary_iff,hh]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,(show evaluateCharacter V A (F 0) 0 = 0 from map_zero _)⟩
  · rintro ⟨h₁,h₂⟩
    refine Prod.ext h₁ (evaluate_injective A (F 0) ?_)
    exact h₂.trans (show evaluateCharacter V A (F 0) 0 = 0 from map_zero _).symm

end ReducedSurface

open ReducedSurface

/-- First variation of any smooth marked Hitchin solution family in
every semiharmonic representative. Define the product velocity by
the two projections on the actual family. No horizontal condition
is imposed on an independently chosen metric rate. We prove that
the criterion in CTW25 §5.2.2 is bidirectional, and apply it to
families with locally constant marked character. -/
theorem markedSemiharmonicVariation [ConnectedSpace G] [ConnectedSpace X]
    [FiniteDimensional ℝ V] {F : ℝ → Transport X G}
    (C : HiggsCurve V A F) (R : ReducedSurface V A (F 0) K)
    (hc : C.HitchinThrough R) (ν : TeichTangent R.surface)
    (T : JointTriple R) (hT : R.Semiharmonic T.fields)
    (ht : R.orbit T = R.centerCurve.jointClass C.components) :
    R.Harmonic ∧ (R.cl T hT).val = R.orbit (curveTriple C hc) ∧
    (∃ a, computed C T a) ∧
    (∀ S : JointTriple R, R.orbit S = R.orbit T ↔ ∃ b, computed C S b) ∧
    R.induced (curveTriple C hc) (metricRate C hc) = C.aTr ∧
    (∀ (S : JointTriple R) (a : AdForm V A (F 0)), computed C S a →
      (∃ Y : AutomorphismField V A (F 0),
        R.centerCurve.Moves Y S.fields (curveTriple C hc).fields ∧
        R.IsFullVariation S
          (R.pullSymmetricRate Y (fun i z => (metricRate C hc).symm.coeff i z))
          (R.pullDaggerRate Y (metricRate C hc).dP) a) ∧
      flatClass a = flatClass C.aTr ∧
      (jointProjection C hc = R.lift ν ↔
        S.nu.tangent = ν ∧ flatClass a = flatClass (zeroForm V A (F 0)))) ∧
    (∀ U : Set ℝ, U ∈ 𝓝 (0 : ℝ) →
      (∀ γ : Path p p, ∀ t ∈ U, ContinuousAt (fun r => (F r).go γ) t ∧
        ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t) →
      (∀ t ∈ U, markedCharacter p (F t) = markedCharacter p (F 0)) →
      T.nu.tangent = ν → jointProjection C hc = R.lift ν) ∧
    (jointProjection C hc = R.lift ν →
      ∀ (S : JointTriple R) (a : AdForm V A (F 0)), computed C S a →
        S.nu.tangent = ν ∧ holonomyDifferential a = 0 ∧
        (∃ u : AdSection V A (F 0), ∀ i z, a.coeff i z = fderiv ℝ (u.coeff i) z) ∧
        flatClass a = flatClass (zeroForm V A (F 0))) := by
  obtain ⟨a,ha⟩ := (computed_exists_iff C hc T).mp ht
  refine ⟨C.central_harmonic hc,ht,⟨a,ha⟩,?_,curve_is_induced C hc,?_,?_,?_⟩
  · intro S
    rw [ht]
    exact computed_exists_iff C hc S
  · intro S b hb
    exact ⟨(computed_iff C hc S b).mp hb,(project_computed C hc hb).2.2,
      exact_iff_lift C hc hb ν⟩
  · intro U hu hs hf hn
    exact Prod.ext ((project_computed C hc ha).1.symm.trans hn)
      (pathTangent_of_constant C.regular hu hs hf)
  · intro h S b hb
    obtain ⟨hn,hz⟩ := (exact_iff_lift C hc hb ν).mp h
    have hd := (stationary_iff b).mpr hz
    exact ⟨hn,hd,primitive_of_stationary b hd,hz⟩



end ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass

end
