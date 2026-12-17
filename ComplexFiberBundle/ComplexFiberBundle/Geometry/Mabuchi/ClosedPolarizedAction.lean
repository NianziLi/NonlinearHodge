import ComplexFiberBundle.Geometry.Mabuchi.CompactOpenImaginaryBound

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open scoped Pointwise

/-- The translated identity chart of a complex Lie group satisfies the
analytic multiplication and conjugation conditions for the orbit calculus.
Its underlying real chart belongs to the maximal smooth atlas. -/
theorem centeredOrbitChart (H : ComplexManifold.{0}) [Group H.carrier]
    [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] :
    ∃ P : LieChart H.carrier H.model,
      P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,H.model) ∞ H.carrier ∧
      ContMDiffAt 𝓘(ℂ,H.model) 𝓘(ℂ,H.model) ∞ P.e.symm 0 := by
  let I := 𝓘(ℂ,H.model)
  let c := chartAt H.model (1 : H.carrier)
  let b := c 1
  let t := Homeomorph.addRight (-b)
  let e := c.trans t.toOpenPartialHomeomorph
  have hs : (1 : H.carrier) ∈ e.source := ⟨mem_chart_source _ _,mem_univ _⟩
  have he : e 1 = 0 := add_neg_cancel b
  have hz : e.symm 0 = 1 := by rw [← he,e.left_inv hs]
  have ht : (0 : H.model) ∈ e.target := he ▸ e.map_source hs
  have hc : ContMDiffOn I I ∞ c c.source := contMDiffOn_chart
  have hci : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
  have hf (g) (hg : g ∈ e.source) : ContMDiffAt I I ∞ e g := by
    have ha : ContMDiffAt I I ∞ t (c g) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
    exact ha.comp g (hc.contMDiffAt (c.open_source.mem_nhds hg.1))
  have hi (x) (hx : x ∈ e.target) : ContMDiffAt I I ∞ e.symm x := by
    have ha : ContMDiffAt I I ∞ t.symm x :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
    exact (hci.contMDiffAt (c.open_target.mem_nhds hx.2)).comp x ha
  have hi0 := hi 0 ht
  have hp : ContDiffAt ℂ ∞
      (fun p : H.model × H.model => e (e.symm p.1 * e.symm p.2)) (0,0) := by
    have a : ContMDiffAt 𝓘(ℂ,H.model × H.model) I ∞ Prod.fst ((0,0) : H.model × H.model) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have b' : ContMDiffAt 𝓘(ℂ,H.model × H.model) I ∞ Prod.snd ((0,0) : H.model × H.model) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    exact contMDiffAt_iff_contDiffAt.mp ((hf (e.symm 0 * e.symm 0) (by simp [hz,hs])).comp
      (0,0) ((hi0.comp (0,0) a).mul (hi0.comp (0,0) b')))
  have hu : ContDiffAt ℂ ∞ (fun x : H.model => e (e.symm x)⁻¹) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((hf (e.symm 0)⁻¹ (by simp [hz,hs])).comp 0 hi0.inv)
  have hv (a : H.carrier) : ContDiffAt ℂ ∞ (fun x => e (a * e.symm x * a⁻¹)) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((hf (a * e.symm 0 * a⁻¹) (by simp [hz,hs])).comp 0
      ((contMDiffAt_const.mul hi0).mul contMDiffAt_const))
  refine ⟨⟨e,hs,he,hp,hu,hv⟩,?_,hi0⟩
  let _ : IsManifold 𝓘(ℝ,H.model) ∞ H.carrier := Submersion.underlyingRealManifold
  apply e.mem_maximalAtlas_of_contMDiffOn
  · intro g hg
    apply ContMDiffAt.contMDiffWithinAt
    have h := hf g hg
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    have h := hi x hx
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩


section
variable [IsTopologicalGroup G.carrier]

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
private theorem evaluationAtInverse (A : PolarizedAction L (complexFrame G))
    (P : LieChart (identityManifold G).carrier G.model)
    (hp : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ P.e.symm 0)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℂ ∞ (actionCoordinate P (fun u => A.act (Subtype.val u)⁻¹) c) (0,z) := by
  let I := 𝓘(ℂ,G.model)
  let C := complexFrame G
  let f (x : G.model) : G.carrier := (Subtype.val (P.e.symm x))⁻¹
  have h₀ : f 0 = 1 := by
    dsimp only [f]
    rw [P.symm_zero]
    exact inv_one
  have hj : ContMDiff I I ∞ (fun x : (identityManifold G).carrier => Subtype.val x) :=
    (identity_contMDiff G).of_le le_top
  have hf : ContMDiffAt I I ∞ f 0 := ((hj _).comp (f := P.e.symm) 0 hp).inv
  let d := fun x => C.read (f x)
  have hr : ContMDiffAt I I ∞ C.read (f 0) := by
    rw [h₀]
    let e := chartAt G.model (1 : G.carrier)
    have he : ContMDiffOn I I ∞ e e.source := contMDiffOn_chart
    have hs : ContMDiffAt I I ∞ (fun x => x - e 1) (e 1) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.sub contDiffAt_const)
    exact hs.comp 1 (he.contMDiffAt (e.open_source.mem_nhds (mem_chart_source _ _)))
  have hd : ContDiffAt ℂ ∞ d 0 := contMDiffAt_iff_contDiffAt.mp (hr.comp 0 hf)
  let j := fun p : G.model × Coord n => (d p.1,p.2)
  have hj : ContDiffAt ℂ ∞ j (0,z) :=
    (hd.comp (0,z) contDiffAt_fst).prodMk contDiffAt_snd
  have ha : ContDiffAt ℂ ∞ (A.eval c) (j (0,z)) := by
    change ContDiffAt ℂ ∞ (A.eval c) (C.read (f 0),z)
    rw [h₀,C.read_one]
    exact A.eval_reg c z hz
  apply (ha.comp (0,z) hj).congr_of_eventuallyEq
  have hm : Tendsto (fun p : G.model × Coord n => f p.1) (𝓝 (0,z)) (𝓝 1) := by
    have h := hf.continuousAt.tendsto.comp (continuous_fst.tendsto ((0,z) : G.model × Coord n))
    rwa [h₀] at h
  have ht : Tendsto (fun p : G.model × Coord n => (A.act (f p.1)).e (c.param p.2))
      (𝓝 (0,z)) (𝓝 (c.param z)) := by
    have h := (A.cont.tendsto (1,c.param z)).comp (hm.prodMk_nhds
      ((c.hol z hz).continuousAt.tendsto.comp (continuous_snd.tendsto ((0,z) : G.model × Coord n))))
    rw [A.one] at h
    exact h
  have hz' : c.param z ∈ chartSet c := ⟨z,hz,rfl⟩
  filter_upwards [hm.eventually C.pt_read,ht.eventually (c.openImage.mem_nhds hz')] with t hi hv
  change recover c ((A.act (f t.1)).e (c.param t.2)) =
    reader c ((A.act (C.pt (C.read (f t.1)))).e (c.param t.2))
  rw [show C.pt (C.read (f t.1)) = f t.1 from hi]
  obtain ⟨u,hu,he⟩ := hv
  change c.param u = (A.act (f t.1)).e (c.param t.2) at he
  rw [← he,(recover_spec c u hu).1]
  exact ((Classical.choose_spec (patchInverse c)).1 u hu).symm

end


/-- For the identity component of the group of automorphisms lifting to the
polarization, realize the closed holomorphic action and the compact real
form *with the same stabilizer*. The inverse in `back` makes pullback a
left action. -/
theorem closedPolarizedAction (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    ∃ P : LieChart (identityManifold G).carrier G.model,
      P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier ∧
      ∃ W : HolAction P n Y, (∀ g, W.back g = A.act (Subtype.val g)⁻¹) ∧
        W.stabilizer om = identityIntersection G (polarizedStabilizer A om) ∧
        IsConnectedCompactForm (identityManifold G) (W.stabilizer om) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨P,hP,hp⟩ := centeredOrbitChart (identityManifold G)
  let v := fun g : (identityManifold G).carrier => underlyingMap (A.act (Subtype.val g))
  let b := fun g : (identityManifold G).carrier => A.act (Subtype.val g)⁻¹
  obtain ⟨hv,hb⟩ := identityActionClosed A ho hL hc
  have hbo (y : Y) : (b 1).e y = y := by
    change (A.act (1 : G.carrier)⁻¹).e y = y
    rw [inv_one,A.one]
  have hbm (g h : (identityManifold G).carrier) (y : Y) :
      (b (g*h)).e y = (b h).e ((b g).e y) := by
    change (A.act (Subtype.val g * Subtype.val h)⁻¹).e y = _
    rw [mul_inv_rev,A.mul]
  have haut (g : (identityManifold G).carrier) : AutZero (b g) := by
    refine ⟨range v,isPreconnected_range hv.continuous,?_,⟨1,?_⟩,⟨g⁻¹,rfl⟩⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨A.act (Subtype.val u),rfl⟩
    · ext y
      exact A.one y
  have he : IsEmbedding (fun g => underlyingMap (b g)) :=
    hv.comp (Homeomorph.inv (identityManifold G).carrier).isEmbedding
  have hcl (u : Bihol n Y) (_ : AutZero u)
      (hu : underlyingMap u ∈ closure (range (fun g => underlyingMap (b g)))) :
      ∃ g, (b g).e = u.e := by
    have sub : range (fun g => underlyingMap (b g)) ⊆ range v := by
      rintro _ ⟨g,rfl⟩
      exact ⟨g⁻¹,rfl⟩
    obtain ⟨g,hg⟩ := hb u (closure_mono sub hu)
    refine ⟨g⁻¹,?_⟩
    change (A.act ((Subtype.val g)⁻¹)⁻¹).e = u.e
    rw [inv_inv,hg]
  have hj : Continuous (fun p : (identityManifold G).carrier × Y => (b p.1).e p.2) :=
    A.cont.comp (((continuous_subtype_val.comp continuous_fst).inv).prodMk continuous_snd)
  let W : HolAction P n Y := {
    back := b
    aut := haut
    one := hbo
    mul := hbm
    embedding := he
    closed := hcl
    joint := hj
    regular := fun c z hz => by
      have h := evaluationAtInverse A P hp c z hz
      exact ⟨h.restrict_scalars ℝ,h.differentiableAt (by simp)⟩ }
  have hw : W.stabilizer om = identityIntersection G (polarizedStabilizer A om) := by
    ext g
    change (Subtype.val g)⁻¹ ∈ polarizedStabilizer A om ↔
      Subtype.val g ∈ polarizedStabilizer A om
    exact (polarizedStabilizer A om).inv_mem_iff
  refine ⟨P,hP,W,fun _ => rfl,hw,?_⟩
  exact (congrArg (IsConnectedCompactForm (identityManifold G)) hw).mpr
    (polarizedIdentityRealForm A ho hL hc).1


open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous

private theorem realLie (H : ComplexManifold.{0}) [Group H.carrier]
    [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] : LieGroup 𝓘(ℝ,H.model) ∞ H.carrier := by
  let _ : IsManifold 𝓘(ℝ,H.model) ∞ H.carrier := Submersion.underlyingRealManifold
  let _ : ContMDiffMul 𝓘(ℝ,H.model) ∞ H.carrier := by
    constructor
    intro x
    have hm := contMDiff_mul 𝓘(ℂ,H.model) ∞ x
    rw [contMDiffAt_iff] at hm ⊢
    exact ⟨hm.1,hm.2.restrict_scalars ℝ⟩
  constructor
  intro g
  have hi := contMDiff_inv 𝓘(ℂ,H.model) ∞ g
  rw [contMDiffAt_iff] at hi ⊢
  exact ⟨hi.1,hi.2.restrict_scalars ℝ⟩


/-- The polarized orbit admits a finite-dimensional smooth quotient
presentation, with a complete induced Mabuchi metric. Its points have
the original scalar curvature, and the quotient embeds as a closed
subspace of each normalized potential space containing the initial form. -/
theorem completePolarizedOrbit (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (r : ℝ) (hc : ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    ∃ P : LieChart (identityManifold G).carrier G.model,
      P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier ∧
      ∃ W : HolAction P n Y, (∀ g, W.back g = A.act (Subtype.val g)⁻¹) ∧
        W.stabilizer om = identityIntersection G (polarizedStabilizer A om) ∧
        IsConnectedCompactForm (identityManifold G) (W.stabilizer om) ∧
        (∀ k : polarizedStabilizer A om, k ∈ connectedComponent (1 : polarizedStabilizer A om) ↔
          (k : G.carrier) ∈ connectedComponent (1 : G.carrier)) ∧
        Function.Injective (orbitForm W om) ∧
        range (orbitForm W om) = range (W.orbit om) ∧
        range (W.orbit om) = (fun g : G.carrier => pull (A.act g) om) ''
          connectedComponent (1 : G.carrier) ∧
        (∀ q, InducedOrbit.PotentialClass om (orbitForm W om q)) ∧
        (∀ q (p : Patch n Y) x, x ∈ p.dom → CscK.scalar (orbitForm W om q p) x = r) ∧
        (∀ (η : Forms n Y) (h : H0 η om),
          letI : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
          IsClosedEmbedding (W.j h) ∧ IsConnected (range (W.j h))) ∧
        ∃ p : OrbitPresentation W om, letI := p.charts; CompleteLengthMetric p.g := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier := realLie (identityManifold G)
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨P,hP,W,hb,hs,hf⟩ := closedPolarizedAction A ho hL ⟨r,hc⟩
  obtain ⟨_,hinj,heq,hpot,hclosed,_⟩ := completeMabuchiOrbitMetric W ho hP
  refine ⟨P,hP,W,hb,hs,hf,(polarizedIdentityRealForm A ho hL ⟨r,hc⟩).2.1,hinj,heq,
    ?_,hpot,?_,?_,exists_completePresentation W ho hP⟩
  · ext w
    constructor
    · rintro ⟨g,rfl⟩
      refine ⟨(Subtype.val g)⁻¹,(g⁻¹).property,?_⟩
      exact congrArg (fun a => pull a om) (hb g).symm
    · rintro ⟨g,hg,rfl⟩
      let u : (identityManifold G).carrier := ⟨g,hg⟩
      refine ⟨u⁻¹,?_⟩
      change pull (W.back u⁻¹) om = pull (A.act g) om
      rw [hb]
      change pull (A.act (g⁻¹)⁻¹) om = _
      rw [inv_inv]
  · intro q p x hx
    obtain ⟨g,hg⟩ : orbitForm W om q ∈ range (W.orbit om) := heq ▸ mem_range_self q
    rw [← hg]
    exact hc (move (W.back g) p) x hx
  · intro η h
    let _ : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
    let _ : ConnectedSpace ((identityManifold G).carrier ⧸ W.stabilizer om) :=
      Function.Surjective.connectedSpace (QuotientGroup.mk_surjective (s := W.stabilizer om))
        QuotientGroup.continuous_mk
    exact ⟨hclosed η h,isConnected_range (hclosed η h).continuous⟩


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
