import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinFiniteHolomorphicOrbit

/-! # Open holomorphic overlaps for the finite gauge quotient charts -/

noncomputable section

set_option quotPrecheck false

open Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section OpenOverlap

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {n : WithTop ℕ∞} {u : U} {v : V} {f : U → V} {back : V → U}

/-- Inverse holomorphic germs give a partial homeomorphism with
holomorphic forward and inverse maps on its open sets. -/
private theorem exists_open_holomorphic_inverse (hn : n ≠ ∞)
    (hf : f u = v)
    (holF : ContDiffAt ℂ n f u) (holB : ContDiffAt ℂ n back v)
    (left : back ∘ f =ᶠ[𝓝 u] id) (right : f ∘ back =ᶠ[𝓝 v] id)
    {good : U → Prop} (nearGood : ∀ᶠ w in 𝓝 u, good w) :
    ∃ e : OpenPartialHomeomorph U V, u ∈ e.source ∧ e u = v ∧
      (e : U → V) = f ∧ (e.symm : V → U) = back ∧
      ContDiffOn ℂ n e e.source ∧ ContDiffOn ℂ n e.symm e.target ∧
      ∀ w ∈ e.source, good w := by
  obtain ⟨A,hA,openA,memA⟩ := eventually_nhds_iff.mp
    ((holF.eventually hn).and (left.and nearGood))
  obtain ⟨B,hB,openB,memB⟩ := eventually_nhds_iff.mp
    ((holB.eventually hn).and right)
  have diffA : ContDiffOn ℂ n f A := fun w hw => (hA w hw).1.contDiffWithinAt
  have diffB : ContDiffOn ℂ n back B := fun z hz => (hB z hz).1.contDiffWithinAt
  let e : OpenPartialHomeomorph U V := {
    toFun := f
    invFun := back
    source := A ∩ f ⁻¹' B
    target := B ∩ back ⁻¹' A
    map_source' := by
      intro w hw
      refine ⟨hw.2,?_⟩
      change back (f w) ∈ A
      rw [show back (f w) = w from (hA w hw.1).2.1]
      exact hw.1
    map_target' := by
      intro z hz
      refine ⟨hz.2,?_⟩
      change f (back z) ∈ B
      rw [show f (back z) = z from (hB z hz.1).2]
      exact hz.1
    left_inv' := fun w hw => (hA w hw.1).2.1
    right_inv' := fun z hz => (hB z hz.1).2
    open_source := diffA.continuousOn.isOpen_inter_preimage openA openB
    open_target := diffB.continuousOn.isOpen_inter_preimage openB openA
    continuousOn_toFun := diffA.continuousOn.mono inter_subset_left
    continuousOn_invFun := diffB.continuousOn.mono inter_subset_left }
  have pre : u ∈ f ⁻¹' B := by rwa [mem_preimage,hf]
  exact ⟨e,⟨memA,pre⟩,hf,rfl,rfl,diffA.mono inter_subset_left,diffB.mono inter_subset_left,
    fun w hw => (hA w hw.1).2.2⟩

variable {H K : Type*} [Group H] [Group K] [Finite H] [MulAction H U] [MulAction K V]

omit [NormedSpace ℂ U] [NormedSpace ℂ V] in
/-- Shrink a finite equivariant local homeomorphism to invariant open
sets on which it is equivariant everywhere. -/
private theorem OpenPartialHomeomorph.exists_invariant_restriction
    (e : OpenPartialHomeomorph U V) (hu : u ∈ e.source) (fixes : ∀ h : H, h • u = u)
    (c : ∀ h : H, ContinuousOn (fun w : U => h • w) e.source)
    (τ : H ≃* K) (equiv : ∀ w ∈ e.source, ∀ h : H, e (h • w) = τ h • e w) :
    ∃ d : OpenPartialHomeomorph U V, u ∈ d.source ∧ d.source ⊆ e.source ∧ d.target ⊆ e.target ∧
      (d : U → V) = e ∧ (d.symm : V → U) = e.symm ∧
      (∀ h : H, ∀ w ∈ d.source, h • w ∈ d.source ∧ d (h • w) = τ h • d w) ∧
      (∀ k : K, ∀ z ∈ d.target, k • z ∈ d.target) := by
  let A : Set U := ⋂ h : H, e.source ∩ (fun w : U => h • w) ⁻¹' e.source
  have openA : IsOpen A :=
    isOpen_iInter_of_finite fun h => (c h).isOpen_inter_preimage e.open_source e.open_source
  have inside : A ⊆ e.source := fun _ hw => (mem_iInter.mp hw 1).1
  have center : u ∈ A := mem_iInter.mpr fun h => ⟨hu,by simpa only [mem_preimage,fixes]⟩
  have stable (h : H) {w : U} (hw : w ∈ A) : h • w ∈ A := by
    apply mem_iInter.mpr
    intro k
    refine ⟨(mem_iInter.mp hw h).2,?_⟩
    change k • (h • w) ∈ e.source
    rw [← mul_smul]
    exact (mem_iInter.mp hw (k*h)).2
  let d := e.restrOpen A openA
  have source : d.source = A := (e.restrOpen_source A openA).trans (inter_eq_right.mpr inside)
  have target : d.target ⊆ e.target := by
    intro z hz
    have hh := d.map_target hz
    have h := e.map_source (inside (source ▸ hh))
    change e (d.symm z) ∈ e.target at h
    change d (d.symm z) ∈ e.target at h
    rwa [d.right_inv hz] at h
  have forward : ∀ h : H, ∀ w ∈ d.source, h • w ∈ d.source ∧ d (h • w) = τ h • d w := by
    intro h w hw
    have hw' : w ∈ A := source ▸ hw
    exact ⟨source.symm ▸ stable h hw',equiv w (inside hw') h⟩
  refine ⟨d,source.symm ▸ center,source.symm ▸ inside,target,rfl,rfl,forward,?_⟩
  intro k z hz
  obtain ⟨h,rfl⟩ := τ.surjective k
  obtain ⟨mem,move⟩ := forward h (d.symm z) (d.map_target hz)
  have ok := d.map_source mem
  rw [move,d.right_inv hz] at ok
  exact ok

end OpenOverlap

section GaugeCharts

variable {Q M E U V : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
  {solution : M → Prop} [MulAction Q (Subtype solution)] [ContinuousConstSMul Q (Subtype solution)]
  {n : WithTop ℕ∞} {x y : Subtype solution}
  [MulAction (MulAction.stabilizer Q x) U] [MulAction (MulAction.stabilizer Q y) V]

/-- A change of uniformizing neighborhoods, with its stabilizer
isomorphism and the common projection to the orbit space. -/
structure FiniteGaugeOverlap
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U)
    (D : FiniteHolomorphicOrbitChart (E := E) n Q solution y V)
    (u : C.source) (v : D.source) where
  stabilizers : MulAction.stabilizer (MulAction.stabilizer Q x) (u : U) ≃*
    MulAction.stabilizer (MulAction.stabilizer Q y) (v : V)
  transition : OpenPartialHomeomorph U V
  point_source : (u : U) ∈ transition.source
  point_value : transition u = (v : V)
  source_subset : transition.source ⊆ C.source
  target_subset : transition.target ⊆ D.source
  forward_holomorphic : ContDiffOn ℂ n transition transition.source
  inverse_holomorphic : ContDiffOn ℂ n transition.symm transition.target
  equivariant (h : MulAction.stabilizer (MulAction.stabilizer Q x) (u : U))
      (w : U) (hw : w ∈ transition.source) :
    h.val • w ∈ transition.source ∧ transition (h.val • w) = (stabilizers h).val • transition w
  target_invariant (k : MulAction.stabilizer (MulAction.stabilizer Q y) (v : V))
      (z : V) (hz : z ∈ transition.target) : k.val • z ∈ transition.target
  projects (w : U) (hw : w ∈ transition.source) :
    C.projection ⟨w,source_subset hw⟩ = D.projection ⟨transition w,target_subset (transition.map_source hw)⟩

/-- An overlap of finite quotient charts is represented on invariant
open neighborhoods by a biholomorphism intertwining the point
stabilizers and commuting with the projections of the charts. -/
theorem FiniteHolomorphicOrbitChart.open_overlap
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U)
    (D : FiniteHolomorphicOrbitChart (E := E) n Q solution y V)
    (hn : n ≠ ∞)
    (act : Q → M → M)
    (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
    (hol : ∀ g a, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) a)
    (u : C.source) (v : D.source) (same : C.projection u = D.projection v) :
    Nonempty (FiniteGaugeOverlap C D u v) := by
  obtain ⟨τ,f,back,hf,_,holF,holB,left,right,project,equiv⟩ :=
    C.overlap_equivariant D act acts hol u v same
  obtain ⟨e,he,center,ef,_,smoothF,smoothB,good⟩ :=
    exists_open_holomorphic_inverse hn hf holF holB left right (project.and equiv)
  have src : e.source ⊆ C.source := by
    intro w hw
    obtain ⟨hp,_,_⟩ := (good w hw).1
    exact hp
  have tgt : e.target ⊆ D.source := by
    intro z hz
    obtain ⟨_,h,_⟩ := (good _ (e.map_target hz)).1
    rw [← ef,e.right_inv hz] at h
    exact h
  let H := MulAction.stabilizer (MulAction.stabilizer Q x) (u : U)
  let K := MulAction.stabilizer (MulAction.stabilizer Q y) (v : V)
  letI := C.finite_stabilizer
  letI : Finite H := Finite.of_injective Subtype.val Subtype.val_injective
  letI : MulAction H U := MulAction.compHom U H.subtype
  letI : MulAction K V := MulAction.compHom V K.subtype
  have fix (h : H) : h • (u : U) = u := MulAction.mem_stabilizer_iff.mp h.property
  have cont (h : H) : ContinuousOn (fun w : U => h • w) e.source :=
    fun w hw => (C.action_holomorphic h.val w (src hw)).continuousAt.continuousWithinAt
  have compat : ∀ w ∈ e.source, ∀ h : H, e (h • w) = τ h • e w := by
    intro w hw h
    rw [ef]
    exact (good w hw).2 h
  obtain ⟨d,hd,subD,subT,df,db,equivD,stableD⟩ :=
    OpenPartialHomeomorph.exists_invariant_restriction e he fix cont τ compat
  refine ⟨⟨τ,d,hd,?_,fun _ hw => src (subD hw),fun _ hz => tgt (subT hz),?_,?_,equivD,stableD,?_⟩⟩
  · rw [df,center]
  · rw [df]
    exact smoothF.mono subD
  · rw [db]
    exact smoothB.mono subT
  · intro w hw
    obtain ⟨hc,ht,project⟩ := (good w (subD hw)).1
    have ed : d w = f w := congrFun (df.trans ef) w
    exact project.trans (congrArg D.projection (Subtype.ext ed.symm))

omit [IsTopologicalGroup Q] [ContinuousConstSMul Q (Subtype solution)] in
/-- A finite chart projection is an open map into the actual orbit
quotient. -/
theorem FiniteHolomorphicOrbitChart.projection_isOpenMap
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U) :
    IsOpenMap C.projection := by
  let K := MulAction.stabilizer Q x
  letI := invariantSliceAction C.source C.stable
  have cont (h : K) : ContinuousOn (fun u : U => h • u) C.source :=
    fun u hu => (C.action_holomorphic h u hu).continuousAt.continuousWithinAt
  letI : ContinuousConstSMul K C.source := ⟨fun h => ((cont h).restrict).subtype_mk _⟩
  exact (C.open_target.isOpenMap_subtype_val.comp C.orbitChart.isOpenMap).comp isOpenMap_quotient_mk'_mul

omit [IsTopologicalGroup Q] [ContinuousConstSMul Q (Subtype solution)] in
/-- Both invariant windows of an overlap project onto the same open
neighborhood in the orbit space. -/
theorem FiniteGaugeOverlap.common_open_patch
    {C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U}
    {D : FiniteHolomorphicOrbitChart (E := E) n Q solution y V}
    {u : C.source} {v : D.source} (O : FiniteGaugeOverlap C D u v) :
    let P := C.projection '' ((Subtype.val : C.source → U) ⁻¹' O.transition.source)
    let R := D.projection '' ((Subtype.val : D.source → V) ⁻¹' O.transition.target)
    IsOpen P ∧ C.projection u ∈ P ∧ P = R := by
  refine ⟨C.projection_isOpenMap _ (O.transition.open_source.preimage continuous_subtype_val),
    ⟨u,O.point_source,rfl⟩,?_⟩
  ext q
  constructor
  · rintro ⟨w,hw,rfl⟩
    have ht := O.transition.map_source hw
    exact ⟨⟨O.transition w,O.target_subset ht⟩,ht,(O.projects w hw).symm⟩
  · rintro ⟨z,hz,rfl⟩
    have hs := O.transition.map_target hz
    refine ⟨⟨O.transition.symm z,O.source_subset hs⟩,hs,?_⟩
    exact (O.projects (O.transition.symm z) hs).trans
      (congrArg D.projection (Subtype.ext (O.transition.right_inv hz)))

end GaugeCharts

section Atlas

variable {Q M E U : Type*} [Group Q] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  {solution : M → Prop} [MulAction Q (Subtype solution)]
  [∀ x : Subtype solution, MulAction (MulAction.stabilizer Q x) U]

/-- A covering family of holomorphic uniformizing charts on the
actual orbit quotient, with compatible open changes of coordinates. -/
structure FiniteHolomorphicGaugeAtlas (n : WithTop ℕ∞) (Q : Type*) [Group Q] [TopologicalSpace Q]
    {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    (solution : M → Prop) [MulAction Q (Subtype solution)]
    (U : Type*) [NormedAddCommGroup U] [NormedSpace ℂ U]
    [∀ x : Subtype solution, MulAction (MulAction.stabilizer Q x) U] where
  chart (x : Subtype solution) : FiniteHolomorphicOrbitChart (E := E) n Q solution x U
  center (x : Subtype solution) : orbitMk (G := Q) x ∈ (chart x).target
  compatible (x y : Subtype solution) (u : (chart x).source) (v : (chart y).source) :
    (chart x).projection u = (chart y).projection v →
      Nonempty (FiniteGaugeOverlap (chart x) (chart y) u v)

variable {n : WithTop ℕ∞}

theorem FiniteHolomorphicGaugeAtlas.covers
    (A : FiniteHolomorphicGaugeAtlas (E := E) n Q solution U)
    (q : MulAction.orbitRel.Quotient Q (Subtype solution)) :
    ∃ x : Subtype solution, q ∈ (A.chart x).target := by
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨x,A.center x⟩

variable [IsTopologicalGroup Q] [ContinuousConstSMul Q (Subtype solution)]

/-- Centered finite charts glue to an atlas through their compatible
partial biholomorphisms. -/
def FiniteHolomorphicGaugeAtlas.ofCharts
    (charts : ∀ x : Subtype solution, FiniteHolomorphicOrbitChart (E := E) n Q solution x U)
    (centers : ∀ x : Subtype solution, orbitMk (G := Q) x ∈ (charts x).target)
    (hn : n ≠ ∞)
    (act : Q → M → M)
    (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
    (hol : ∀ g a, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) a) :
    FiniteHolomorphicGaugeAtlas (E := E) n Q solution U where
  chart := charts
  center := centers
  compatible x y u v same := (charts x).open_overlap (charts y) hn act acts hol u v same

variable {G : Type*} [TopologicalSpace G] [Zero G] [ProperSMul Q (Subtype solution)]
  [∀ x : Subtype solution, Finite (MulAction.stabilizer Q x)]
  [∀ x : Subtype solution, ContinuousConstSMul (MulAction.stabilizer Q x) U]

/-- Construct the finite quotient atlas from the local products and
the finite holomorphic stabilizer actions of the solution locus. -/
theorem exists_finiteHolomorphicGaugeAtlas
    (act₀ : G × M → M)
    (products : ∀ x : Subtype solution, SolutionProductGerm (U := U) act₀ solution x.val)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act₀ (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = act₀ (a,(z : M)))
    (fixes : ∀ (x : Subtype solution) (h : MulAction.stabilizer Q x), h • (0 : U) = 0)
    (equivariant : ∀ (x : Subtype solution) (h : MulAction.stabilizer Q x), ∀ᶠ u in 𝓝 (0 : U),
      ∀ hu : solution ((products x).sectionMap u), (products x).sectionMap (h • u) =
        ((h : Q) • (⟨(products x).sectionMap u,hu⟩ : Subtype solution) : Subtype solution).val)
    (sectionHol : ∀ x, ∀ᶠ u in 𝓝 (0 : U),
      ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (products x).sectionMap u)
    (labelHol : ∀ x, ∀ᶠ z in 𝓝 x.val,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n (fun z => ((products x).coordinates z).2) z)
    (stabilizerHol : ∀ (x : Subtype solution) (h : MulAction.stabilizer Q x) u,
      ContDiffAt ℂ n (fun w : U => h • w) u)
    (hn : n ≠ ∞)
    (act : Q → M → M)
    (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
    (hol : ∀ g a, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) a) :
    Nonempty (FiniteHolomorphicGaugeAtlas (E := E) n Q solution U) := by
  have charts : ∀ x : Subtype solution,
      ∃ C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U,
        0 ∈ C.source ∧ orbitMk (G := Q) x ∈ C.target := fun x =>
    (products x).exists_finiteHolomorphicOrbitChart x groupChart one_mem chart_one identity
      compatible (fixes x) (equivariant x) (sectionHol x) (labelHol x) (stabilizerHol x)
  choose C _ center using charts
  exact ⟨FiniteHolomorphicGaugeAtlas.ofCharts C center hn act acts hol⟩

end Atlas

end NonlinearHodge.PaperGeometry.HitchinSlice
