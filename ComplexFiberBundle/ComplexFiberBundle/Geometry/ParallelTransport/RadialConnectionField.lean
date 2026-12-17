import ComplexFiberBundle.Geometry.ParallelTransport.RadialSegments

/-! The holomorphic autonomous system for radial transport in moving coordinates. -/

open TopologicalSpace Set Filter Metric
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections.Definition310
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexFiberBundle.Geometry.ParallelTransport.Radial

set_option maxHeartbeats 2400000

universe u v w

open CoverDolbeault SplittingCochains
open NzLean.HolomorphicConnections.RealBundleTransport
variable {X S E B V ι : Type u}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  {f : X → S} {U : OpenCover X ι}
  (P : AdaptedFibration E B V f U)

theorem chartMem (i : ι) {x : X} (hx : x ∈ (P.atlas.chart i).source) :
    x ∈ U.U i := by rw [P.atlas.source i] at hx; exact hx

theorem chartD (i : ι) {x : X} (hx : x ∈ (P.atlas.chart i).source) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B × V) (P.atlas.chart i) x := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (P.atlas.total_derivative i ⟨x,chartMem P i hx⟩).mdifferentiableAt

theorem invD (hi : P.atlas.InverseHolomorphic) (i : ι)
    {w : B × V} (hw : w ∈ (P.atlas.chart i).target) :
    MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,E) (P.atlas.chart i).symm w := by
  let e := P.atlas.chart i
  have h := hi i ⟨_,chartMem P i (e.map_target hw)⟩
  change MDifferentiableAt _ _ e.symm (e (e.symm w)) at h
  rwa [e.right_inv hw] at h

theorem slice (i : ι) {s : S} (hs : s ∈ (P.atlas.base i).source) {z : V}
    (hz : (P.atlas.base i s,z) ∈ (P.atlas.chart i).target) :
    f ((P.atlas.chart i).symm (P.atlas.base i s,z)) = s := by
  let e := P.atlas.chart i
  let b := P.atlas.base i
  let x : U.U i := ⟨_,chartMem P i (e.map_target hz)⟩
  apply b.injOn (P.atlas.inBase i x) hs
  exact (P.atlas.adapted i x).symm.trans (congrArg Prod.fst (e.right_inv hz))

include P in
/-- The image of a coordinate domain is open even if no assumption
of local triviality is made. -/
theorem baseOpen (i : ι) : IsOpen (f '' (U.U i : Set X)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let e := P.atlas.chart i
  let b := P.atlas.base i
  have he : x ∈ e.source := (P.atlas.source i).symm ▸ hx
  have hb := P.atlas.inBase i ⟨x,hx⟩
  have h : (b (f x),(e x).2) ∈ e.target := by
    have eq : (e x).1 = b (f x) := P.atlas.adapted i ⟨x,hx⟩
    rw [← eq,Prod.mk.eta]
    exact e.map_source he
  have hn : ContinuousAt (fun s => (b s,(e x).2)) (f x) :=
    (b.continuousAt hb).prodMk continuousAt_const
  filter_upwards [b.open_source.mem_nhds hb,hn.eventually (e.open_target.eventually_mem h)]
    with s hs hz
  exact ⟨_,chartMem P i (e.map_target hz),slice P i hs hz⟩

variable (o : S)

def coordChange (i : ι) : B → B := (P.atlas.base i) ∘ (chartAt B o).symm

theorem changeD [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] (i : ι) (x : U.U i) (hs : f x.val ∈ (chartAt B o).source) :
    ContDiffAt ℂ ∞ (coordChange P o i) (chartAt B o (f x.val)) := by
  let b := chartAt B o
  let W := b.target ∩ b.symm ⁻¹' (f '' (U.U i : Set X))
  have hW : IsOpen W := b.symm.isOpen_inter_preimage (baseOpen P i)
  have hx : b (f x.val) ∈ W := ⟨b.map_source hs, x.val,x.property,(b.left_inv hs).symm⟩
  have diff : DifferentiableOn ℂ (coordChange P o i) W := by
    intro w hw
    obtain ⟨y,hy,e⟩ := hw.2
    have d : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (P.atlas.base i) (b.symm w) := by
      rw [← e]
      exact (P.atlas.base_derivative i ⟨y,hy⟩).mdifferentiableAt
    exact (mdifferentiableAt_iff_differentiableAt.mp (d.comp w
      ((mdifferentiable_chart (I := 𝓘(ℂ,B)) o).mdifferentiableAt_symm hw.1))).differentiableWithinAt
  let : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  exact (MultiComplexRegularity.differentiableOn_contDiffOn_complex hW diff).contDiffAt
    (hW.mem_nhds hx)

def frame (i : ι) : OpenPartialHomeomorph (B × X) (B × B × V) :=
  (OpenPartialHomeomorph.refl B).prod
    ((P.atlas.chart i).restr (f ⁻¹' (chartAt B o).source))

theorem inFrame (i : ι) (q : B × X) : q ∈ (frame P o i).source ↔
    q.2 ∈ (P.atlas.chart i).source ∧ f q.2 ∈ (chartAt B o).source := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr
    fun x => (P.atlas.holomorphic x).continuousAt
  change q.1 ∈ (univ : Set B) ∧ q.2 ∈ ((P.atlas.chart i).restr
    (f ⁻¹' (chartAt B o).source)).source ↔ _
  rw [OpenPartialHomeomorph.restr_source' _ _ ((chartAt B o).open_source.preimage cf)]
  exact and_iff_right (mem_univ q.1)

theorem frameD (i : ι) :
    MDifferentiableOn (𝓘(ℂ,B).prod 𝓘(ℂ,E)) 𝓘(ℂ,B × B × V) (frame P o i)
      (frame P o i).source := by
  intro q hq
  have h := ((inFrame P o i q).mp hq).1
  apply MDifferentiableAt.mdifferentiableWithinAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have d : MDifferentiableAt (𝓘(ℂ,B).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) Prod.snd q := mdifferentiableAt_snd
  have d' : MDifferentiableAt (𝓘(ℂ,B).prod 𝓘(ℂ,E)) 𝓘(ℂ,B) Prod.fst q := mdifferentiableAt_fst
  exact d'.prodMk ((chartD P i h).comp q d)

theorem frameInvD (hi : P.atlas.InverseHolomorphic) (i : ι) :
    MDifferentiableOn 𝓘(ℂ,B × B × V) (𝓘(ℂ,B).prod 𝓘(ℂ,E)) (frame P o i).symm
      (frame P o i).target := by
  intro q hq
  have h : q.2 ∈ (P.atlas.chart i).target := hq.2.1
  apply MDifferentiableAt.mdifferentiableWithinAt
  have d : MDifferentiableAt 𝓘(ℂ,B × B × V) 𝓘(ℂ,B × V) Prod.snd q :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have d' : MDifferentiableAt 𝓘(ℂ,B × B × V) 𝓘(ℂ,B) Prod.fst q :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  exact d'.prodMk ((invD P hi i h).comp q d)

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  (A : SmoothConnection (E := E) (B := B) (f := f) P.atlas.smoothHomForms)

/-- The hypothesis on the atlas is holomorphicity of the inverse
adapted coordinates. The hypothesis on the connection is holomorphicity
of its matrix in these coordinates, with no first integral assumed. -/
structure Holomorphic : Prop where
  inv : P.atlas.InverseHolomorphic
  matrix : ∀ i, DifferentiableOn ℂ (liftMatrix P A i) (P.atlas.chart i).target

/-- The first coordinate stores the constant velocity in the one
fixed base chart. The base component in moving coordinates must be
transformed by the Jacobian. The lifted point is the other coordinate. -/
def field (i : ι) (w : B × B × V) : B × B × V :=
  (0,liftMatrix P A i w.2 (fderiv ℂ (coordChange P o i)
    (chartAt B o (f ((P.atlas.chart i).symm w.2))) w.1))

theorem fieldD (H : Holomorphic P A) (i : ι) :
    DifferentiableOn ℂ (field P o A i) (frame P o i).target := by
  intro w hw
  let e := P.atlas.chart i
  have he : w.2 ∈ e.target := hw.2.1
  let x : U.U i := ⟨_,chartMem P i (e.map_target he)⟩
  have hs : f x.val ∈ (chartAt B o).source :=
    ((inFrame P o i _).mp ((frame P o i).map_target hw)).2
  have cd : DifferentiableAt ℂ (fun v => chartAt B o (f (e.symm v))) w.2 := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact ((mdifferentiable_chart (I := 𝓘(ℂ,B)) o).mdifferentiableAt hs).comp w.2
      ((P.atlas.holomorphic x.val).comp w.2 (invD P H.inv i he))
  have df : DifferentiableAt ℂ (fderiv ℂ (coordChange P o i)) (chartAt B o (f x.val)) :=
    ((changeD P o i x hs).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have dh : DifferentiableAt ℂ
      (fun z => fderiv ℂ (coordChange P o i) (chartAt B o (f (e.symm z)))) w.2 :=
    DifferentiableAt.comp (g := fderiv ℂ (coordChange P o i))
      (f := fun z => chartAt B o (f (e.symm z))) w.2 df cd
  have cm := (H.matrix i).differentiableAt (e.open_target.mem_nhds he)
  apply DifferentiableAt.differentiableWithinAt
  exact (differentiableAt_const _).prodMk ((cm.comp w differentiableAt_snd).clm_apply
    ((dh.comp w differentiableAt_snd).clm_apply differentiableAt_fst))

theorem equation {a b : S} (C : Patch B o) (ha : a ∈ C.domain) (hb : b ∈ C.domain)
    (c : TotalPath P) (hc : IsHorizontalLift P A (C.path ha hb) c)
    (i : ι) (t : ℝ) (ht : t ∈ timeInterval)
    (h : (Patch.slope B o a b,c.curve t) ∈ (frame P o i).source) :
    HasDerivWithinAt (fun q => frame P o i (Patch.slope B o a b,c.curve q))
      (field P o A i (frame P o i (Patch.slope B o a b,c.curve t))) timeInterval t := by
  let e := P.atlas.chart i
  obtain ⟨he,hs⟩ := (inFrame P o i _).mp h
  let x : U.U i := ⟨c.curve t,chartMem P i he⟩
  have eq : chartAt B o (f (c.curve t)) = Patch.line B o a b t := by
    rw [(hc _ ht).1]
    exact (chartAt B o).right_inv (C.sub (C.lineInside ha hb ht))
  have hd : ContDiffAt ℂ ∞ (coordChange P o i) (Patch.line B o a b t) := by
    rw [← eq]
    exact changeD P o i x hs
  have dh := (hd.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have d : HasDerivAt (baseCoord P (C.path ha hb) i)
      (fderiv ℂ (coordChange P o i) (Patch.line B o a b t) (Patch.slope B o a b)) t :=
    dh.comp_hasDerivAt t (Patch.lineDeriv (B := B) o a b t)
  have hv : velocity (baseCoord P (C.path ha hb) i) t =
      fderiv ℂ (coordChange P o i) (Patch.line B o a b t) (Patch.slope B o a b) :=
    d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have ht' := chartEquation P A (C.path ha hb) c hc i t ht x.property
  rw [hv] at ht'
  change HasDerivWithinAt (fun q => (Patch.slope B o a b,e (c.curve q)))
    (0,liftMatrix P A i (e (c.curve t)) (fderiv ℂ (coordChange P o i)
       (chartAt B o (f (e.symm (e (c.curve t))))) (Patch.slope B o a b))) timeInterval t
  rw [e.left_inv he,eq]
  exact (hasDerivAt_const t (Patch.slope B o a b)).hasDerivWithinAt.prodMk ht'

end ComplexFiberBundle.Geometry.ParallelTransport.Radial
end
