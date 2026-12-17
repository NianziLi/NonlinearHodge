import ComplexFiberBundle.Geometry.WeilCriterion.ExtendClutching

noncomputable section
open TopologicalSpace Set Filter Topology
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections
open PolygonEdgePresentation hiding Flat
open FlatPrincipalDeckDescent
open PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open ComplexFiberBundle.Topology.Surfaces.Clutching
open NonlinearHodge.PaperGeometry.FlatCharts
open ComplexFiberBundle.Algebra.LieGroups
namespace NonlinearHodge.PaperGeometry.Weil.CurveCover

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G ι : Type} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {O : ι → Opens S} {g : ι → ι → S → G}


open ComplexFiberBundle.Topology.Surfaces
variable (cov : ∀ x, ∃ i, x ∈ O i)
    (cont : ∀ i j, ContinuousOn (g i j) (O i ∩ O j))
    (law : ∀ i j k x, x ∈ O i → x ∈ O j → x ∈ O k → g j k x * g i j x = g i k x)

variable [ChartedSpace ℂ S] {s : S} {k : ℕ} {P : Presentation s k}
    {v : (principalCore cov cont law).TotalSpace} {c : FundamentalGroup G 1}
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [SimplyConnectedSpace L] [LocallyPathConnectedSpace G]
    (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (χ : G →ₜ* ℂˣ)


/-- Extend the correction on the disk, then descend each local label from
the compact disk using its quotient topology, including at every vertex. -/
theorem section_of_winding_zero (hc : Characteristic (principalCore cov cont law) v P c)
    (hz : characterWindingHom p cover onto χ (Additive.ofMul c) = 0) :
    ∃ f : ι → S → ℂˣ, (∀ i, ContinuousOn (f i) (O i)) ∧
      ∀ i j x, x ∈ O i → x ∈ O j → f j x = χ (g i j x) * f i x := by
  let Z := principalCore cov cont law
  obtain ⟨a,⟨e,he,M,_⟩,l,hl,rfl⟩ := hc
  let r : Path (1:ℂˣ) 1 := (l.map χ.continuous).cast (map_one χ).symm (map_one χ).symm
  have hzero : FundamentalGroup.fromPath (X := TopCat.of ℂˣ) (x := 1)
      (Path.Homotopic.Quotient.mk r) = 1 := by
    change complexUnitsWindingEquiv (Additive.ofMul (characterOnFundamentalGroup p cover onto χ
      (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1)
        (Path.Homotopic.Quotient.mk l)))) = 0 at hz
    rw [AddEquiv.map_eq_zero_iff] at hz
    exact (characterOnFundamentalGroup_fromPath p cover onto χ l).symm.trans hz
  let a' : C(Circle,ℂˣ) := ⟨fun z => χ (a z),χ.continuous.comp a.continuous⟩
  obtain ⟨B,hB⟩ := extend_zero_winding a' r (fun t => congrArg χ (hl t)) hzero
  let D := P.diskMap e
  let T (i : ι) (z : RoundDisk) := χ (Z.localTriv i (M.δ z)).2 * B z
  have equal (i : ι) (z w : RoundDisk) (hi : D z ∈ O i) (h : D z = D w) :
      T i z = T i w := by
    by_cases hz : ‖z.val‖ < 1
    · exact congrArg (T i) (P.diskMap_fibre e he z w hz h)
    by_cases hw : ‖w.val‖ < 1
    · exact congrArg (T i) (P.diskMap_fibre e he w z hw h.symm).symm
    obtain ⟨u,rfl⟩ : ∃ u : Circle, diskRim u = z :=
      ⟨⟨z.val,mem_sphere_zero_iff_norm.mpr ((mem_closedBall_zero_iff.mp z.property).eq_or_lt.resolve_right hz)⟩,rfl⟩
    obtain ⟨u',rfl⟩ : ∃ u' : Circle, diskRim u' = w :=
      ⟨⟨w.val,mem_sphere_zero_iff_norm.mpr ((mem_closedBall_zero_iff.mp w.property).eq_or_lt.resolve_right hw)⟩,rfl⟩
    obtain ⟨b,hb,_⟩ := P.boundaryFactor e he
    have showT (t : Circle) (ht : D (diskRim t) ∈ O i)
        (hy : D (diskRim t) = P.roseMap (b u')) :
        T i (diskRim t) = χ (Z.localTriv i (M.τ (b u'))).2 := by
      have hmem : Z.proj (M.δ (diskRim t)) ∈ Z.baseSet i :=
        (M.disk_proj _).symm ▸ ht
      unfold T
      rw [hB,← M.on_rim _ _ hy,right_label Z (principalCore_changes cov cont law) i _ hmem,map_mul]
      rfl
    exact (showT u hi (h.trans (hb u'))).trans (showT u' (h ▸ hi) (hb u')).symm
  have hq : IsQuotientMap D := P.diskMap_quotient e
  choose y hy using hq.surjective
  refine ⟨fun i x => T i (y x),?_,?_⟩
  · intro i
    let V : Set S := O i
    let W := D ⁻¹' V
    have hq' := hq.restrictPreimage_isOpen (O i).isOpen
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply hq'.continuous_iff.mpr
    have hδ : Continuous (fun w : W => Z.localTriv i (M.δ w.val)) := by
      apply (Z.localTriv i).continuousOn_toFun.comp_continuous
        (M.δ.continuous.comp continuous_subtype_val)
      intro w
      change Z.proj (M.δ w.val) ∈ Z.baseSet i
      rw [M.disk_proj]
      exact w.property
    have ht : Continuous (fun w : W => T i w.val) :=
      (χ.continuous.comp hδ.snd).mul (B.continuous.comp continuous_subtype_val)
    apply ht.congr
    intro w
    exact equal i _ _ w.property (hy (D w.val)).symm
  · intro i j x hi hj
    have hp : (M.δ (y x)).1 = x := (M.disk_proj _).trans (hy x)
    dsimp only [T,Z]
    rw [principalCore_chart cov cont law (M.δ (y x)) i j (hp.symm ▸ hi) (hp.symm ▸ hj),hp,
      map_mul,mul_assoc]

end NonlinearHodge.PaperGeometry.Weil.CurveCover
end

noncomputable section
open TopologicalSpace Set Filter Topology
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections
open PolygonEdgePresentation hiding Flat
open FlatPrincipalDeckDescent
open PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open ComplexFiberBundle.Topology.Surfaces.Clutching
open NonlinearHodge.PaperGeometry.FlatCharts
open ComplexFiberBundle.Algebra.LieGroups
namespace NonlinearHodge.PaperGeometry.Weil.CurveCover

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G ι : Type} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {O : ι → Opens S} {g : ι → ι → S → G}


open ComplexFiberBundle.Topology.Surfaces
variable (cov : ∀ x, ∃ i, x ∈ O i)
    (cont : ∀ i j, ContinuousOn (g i j) (O i ∩ O j))
    (law : ∀ i j k x, x ∈ O i → x ∈ O j → x ∈ O k → g j k x * g i j x = g i k x)


section Twist
variable (χ : G →ₜ* ℂˣ)

/-- Reframe the character line by the functions furnished by the exact Chern cocycle.
This gives an actual continuous equivariant map from the original total space. -/
theorem character_flat_model (b : ι → S → ℂˣ) (a : ι → ι → ℂˣ)
    (hb : ∀ i, ContinuousOn (b i) (O i))
    (he : ∀ i j x, x ∈ O i → x ∈ O j → b j x * χ (g i j x) = a i j * b i x) :
    ∃ (W : FiberBundleCore ι S ℂˣ) (φ : C((principalCore cov cont law).TotalSpace,W.TotalSpace)),
      Flat W ∧ PrincipalChanges W ∧ (∀ v, W.proj (φ v) = (principalCore cov cont law).proj v) ∧
      ∀ v y, φ (actRight (principalCore cov cont law) v y) = actRight W (φ v) (χ y) := by
  let Z := principalCore cov cont law
  let t : ι → ι → S → ℂˣ := fun i j _ => a i j
  have ct (i j : ι) : ContinuousOn (t i j) (O i ∩ O j) := continuousOn_const
  have lt (i j k : ι) (x : S) (hi : x ∈ O i) (hj : x ∈ O j) (hk : x ∈ O k) :
      t j k x * t i j x = t i k x := by
    suffices h : t j k x * t i j x * b i x = t i k x * b i x from mul_right_cancel h
    unfold t
    rw [mul_assoc,←he i j x hi hj,←mul_assoc,←he j k x hj hk,mul_assoc,
      ←map_mul,law i j k x hi hj hk,he i k x hi hk]
  let W := principalCore cov ct lt
  let φ (v : Z.TotalSpace) : W.TotalSpace := ⟨v.1,b (Z.indexAt v.1) v.1 * χ (fiberValue Z v)⟩
  have local_expr (i : ι) (v : Z.TotalSpace) (hi : v.1 ∈ O i) :
      (W.localTriv i (φ v)).2 = b i v.1 * χ (Z.localTriv i v).2 := by
    change a (Z.indexAt v.1) i * (b (Z.indexAt v.1) v.1 * χ (fiberValue Z v)) =
      b i v.1 * χ (g (Z.indexAt v.1) i v.1 * (fiberValue Z v))
    rw [map_mul,←mul_assoc,←mul_assoc,he _ i _ (Z.mem_baseSet_at _) hi]
  have hc : Continuous φ := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    let i := Z.indexAt v.1
    have hi : v.1 ∈ O i := Z.mem_baseSet_at _
    have h : ∀ᶠ u in 𝓝 v, u.1 ∈ O i :=
      Z.continuous_proj.continuousAt.eventually ((O i).isOpen.mem_nhds hi)
    have hφ : ∀ᶠ u in 𝓝 v, φ u ∈ (W.localTriv i).source := h
    apply ((W.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hφ).mpr
    have h₀ := Z.continuous_proj.continuousAt (x := v)
    have h₁ := ((hb i).continuousAt ((O i).isOpen.mem_nhds hi)).comp h₀
    have h₂ := (Z.localTriv i).toOpenPartialHomeomorph.continuousAt
      (show v ∈ (Z.localTriv i).source from hi)
    apply (h₀.prodMk (h₁.mul (χ.continuous.continuousAt.comp h₂.snd))).congr
    exact h.mono fun u hu => Prod.ext rfl (local_expr i u hu).symm
  refine ⟨W,⟨φ,hc⟩,fun i j y => ?_,principalCore_changes cov ct lt,fun _ => rfl,?_⟩
  · exact IsLocallyConstant.of_constant _ (fun _ _ => rfl)
  · intro v y
    change (⟨v.1,b (Z.indexAt v.1) v.1 * χ ((fiberValue Z v) * y)⟩ : W.TotalSpace) =
      ⟨v.1,b (Z.indexAt v.1) v.1 * χ (fiberValue Z v) * χ y⟩
    rw [map_mul,mul_assoc]

end Twist

variable [ChartedSpace ℂ S] {s : S} {k : ℕ} {P : Presentation s k}
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [SimplyConnectedSpace L] [LocallyPathConnectedSpace G]
    (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (χ : G →ₜ* ℂˣ)


omit [IsTopologicalGroup G] in
/-- A bundle map compatible with the character carries the complete marked
clutching datum to the mapped loop with all normalization conditions intact. -/
theorem push_characteristic {Z : FiberBundleCore ι S G} {W : FiberBundleCore ι S ℂˣ}
    (φ : C(Z.TotalSpace,W.TotalSpace)) (hφ : ∀ v, W.proj (φ v) = Z.proj v)
    (ha : ∀ v y, φ (actRight Z v y) = actRight W (φ v) (χ y))
    {v : Z.TotalSpace} {c : FundamentalGroup G 1} (hc : Characteristic Z v P c) :
    W.proj (φ v) = s ∧ Characteristic W (φ v) P (characterOnFundamentalGroup p cover onto χ c) := by
  obtain ⟨a,⟨e,he,M,u,hu,hm⟩,l,hl,rfl⟩ := hc
  let a' : C(Circle,ℂˣ) := ⟨fun z => χ (a z),χ.continuous.comp a.continuous⟩
  let hM : Matching W (φ v) P e a' :=
    { τ := φ.comp M.τ
      δ := φ.comp M.δ
      graph_proj := fun x => (hφ _).trans (M.graph_proj x)
      disk_proj := fun x => (hφ _).trans (M.disk_proj x)
      base := congrArg φ M.base
      corner := congrArg φ M.corner
      on_rim := fun t y h => (ha _ _).symm.trans (congrArg φ (M.on_rim t y h)) }
  have hv : W.proj (φ v) = s := by
    rw [←hM.base,hM.graph_proj,graph_vertex]
  refine ⟨hv,a',⟨e,he,hM,φ.comp u,fun x => (hφ _).trans (hu x),?_⟩,
    (l.map χ.continuous).cast (map_one χ).symm (map_one χ).symm,fun t => congrArg χ (hl t),
    (characterOnFundamentalGroup_fromPath p cover onto χ l).symm⟩
  intro z hz
  exact (congrArg φ (hm z hz)).trans (ha (M.δ z) (a (unitAngle z hz)))

/-- Commutativity of the universal cover of the complex units kills every lifted
commutator. This uses a comparison for the given marking and the given frame. -/
theorem flat_line_characteristic [ConnectedSpace S]
    {W : FiberBundleCore ι S ℂˣ} (flat : Flat W) (pr : PrincipalChanges W)
    {v : W.TotalSpace} (hv : W.proj v = s) {c : FundamentalGroup ℂˣ 1}
    (hc : Characteristic W v P c) : c = 1 := by
  have : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
  obtain ⟨d⟩ := bundleDescent S ℂˣ W flat pr s
  choose w hw using fun j : Letter k => complexExponentialCover_surjective (d.ρ (loop (P.α j)))
  have h := ComplexFiberBundle.Geometry.WeilCriterion.any_frame_endpoint d P pr
    complexExponentialCover_covering hv c hc w hw
  have comm (a b : Multiplicative ℂ) : commWord a b = 1 := by
    rw [commWord,mul_right_comm a b a⁻¹,mul_inv_cancel,one_mul,mul_inv_cancel]
  apply (endpointKernelEquiv complexExponentialCover complexExponentialCover_covering).injective
  apply Subtype.ext
  rw [h,relator_eval,map_one]
  simp [comm]

end NonlinearHodge.PaperGeometry.Weil.CurveCover
end

noncomputable section
open TopologicalSpace Set Filter Topology
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections
open PolygonEdgePresentation hiding Flat
open FlatPrincipalDeckDescent
open PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open ComplexFiberBundle.Topology.Surfaces.Clutching
open NonlinearHodge.PaperGeometry.FlatCharts
open ComplexFiberBundle.Algebra.LieGroups
namespace NonlinearHodge.PaperGeometry.Weil.CurveCover

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G ι : Type} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {O : ι → Opens S} {g : ι → ι → S → G}


variable (cov : ∀ x, ∃ i, x ∈ O i)
    (cont : ∀ i j, ContinuousOn (g i j) (O i ∩ O j))
    (law : ∀ i j k x, x ∈ O i → x ∈ O j → x ∈ O k → g j k x * g i j x = g i k x)

variable [ChartedSpace ℂ S] [CompactSpace S] [ConnectedSpace S] [T2Space S]
    [Fintype ι] {change : ι → ι → S → ℂ →L[ℂ] ℂ}
    (e : Remak.CurveFrames O change)
    (doubles : ∀ i j, ((O i : Set S) ∩ O j).Nonempty →
      SimplyConnectedSpace ↥((O i : Set S) ∩ O j))
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [SimplyConnectedSpace L] [LocallyPathConnectedSpace G]
    (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (χ : G →ₜ* ℂˣ)


include doubles e in
/-- The logarithmic Chern cocycle of the character line is exact over ℂ
if and only if the given marked clutching element has zero character winding.
The cover of the base need not come with a chosen fundamental cycle. -/
theorem chernExact_iff_winding
    (A : LineTransitionLogs (E := ℂ) O)
    (agree : ∀ i j x, A.transition i j x = χ (g i j x))
    {s : S} {k : ℕ} {P : Presentation s k}
    {v : (principalCore cov cont law).TotalSpace} {c : FundamentalGroup G 1}
    (hc : Characteristic (principalCore cov cont law) v P c) :
    A.ChernExact ↔ characterWindingHom p cover onto χ (Additive.ofMul c) = 0 := by
  constructor
  · intro h
    obtain ⟨b,a,hb,he⟩ := flat_frames cov e A h
    obtain ⟨W,φ,flat,hW,hφ,ha⟩ := character_flat_model cov cont law χ b a hb
      (fun i j x hi hj => by rw [←agree]; exact he i j x hi hj)
    obtain ⟨hv,hc'⟩ := push_characteristic p cover onto χ φ hφ ha hc
    have hz := flat_line_characteristic flat hW hv hc'
    change complexUnitsWindingEquiv
      (Additive.ofMul (characterOnFundamentalGroup p cover onto χ c)) = 0
    rw [hz, AddEquiv.map_eq_zero_iff]
    rfl
  · intro h
    obtain ⟨f,hf,he⟩ := section_of_winding_zero cov cont law p cover onto χ hc h
    exact chernExact_of_section A doubles f hf
      (fun i j x hi hj => by rw [agree]; exact he i j x hi hj)

end NonlinearHodge.PaperGeometry.Weil.CurveCover
end
