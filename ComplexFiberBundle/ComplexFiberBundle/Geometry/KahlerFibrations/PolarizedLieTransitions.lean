import ComplexFiberBundle.Geometry.KahlerFibrations.RegularActionFamilies
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedAssociatedConverse
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedGroupReductivity


noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "Z" => Coord n

/-- The concrete polarized group and its given complex Lie presentation. -/
def polarizedModel (A : PolarizedAction L (complexFrame G)) :
    G.carrier ≃* polarizedGroup L := by
  let e : G.carrier →* polarizedGroup L :=
    { toFun g := ⟨A.act g,A.lift g⟩
      map_one' := Subtype.ext (bihol_ext A.one)
      map_mul' g h := Subtype.ext (bihol_ext (A.mul g h)) }
  apply MulEquiv.ofBijective e
  constructor
  · intro g h hh
    apply A.faithful
    exact congrArg (fun u : polarizedGroup L => fun y => u.val.e y) hh
  · intro u
    obtain ⟨g,hg⟩ := (A.image _).mp u.property
    exact ⟨g,Subtype.ext (bihol_ext hg)⟩

/-- The same identification on the metric stabilizer. -/
def unitaryModel (A : PolarizedAction L (complexFrame G)) (om : Forms n Y) :
    polarizedStabilizer A om ≃* unitaryGroup L om := by
  let e : polarizedStabilizer A om →* unitaryGroup L om :=
    { toFun k := ⟨A.act k.val,k.property,A.lift k.val⟩
      map_one' := Subtype.ext (bihol_ext A.one)
      map_mul' g h := Subtype.ext (bihol_ext (A.mul g.val h.val)) }
  apply MulEquiv.ofBijective e
  constructor
  · intro g h hh
    apply Subtype.ext
    apply A.faithful
    exact congrArg (fun u : unitaryGroup L om => fun y => u.val.e y) hh
  · intro u
    obtain ⟨g,hg⟩ := (A.image _).mp u.property.2
    have h : g ∈ polarizedStabilizer A om := by
      change pull (A.act g) om = om
      rw [bihol_ext hg]
      exact u.property.1
    exact ⟨⟨g,h⟩,Subtype.ext (bihol_ext hg)⟩

omit [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem polarizedModel_eval (A : PolarizedAction L (complexFrame G)) (g : polarizedGroup L)
    (y : Y) : (A.act ((polarizedModel A).symm g)).e y = evalGroup _ g y :=
  congrArg (fun u : polarizedGroup L => u.val.e y) ((polarizedModel A).apply_symm_apply g)

omit [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem unitaryModel_eval (A : PolarizedAction L (complexFrame G)) (g : unitaryGroup L om)
    (y : Y) : (A.act ((unitaryModel A om).symm g).val).e y = evalGroup _ g y :=
  congrArg (fun u : unitaryGroup L om => u.val.e y) ((unitaryModel A om).apply_symm_apply g)

variable [CompactSpace Y] [T2Space Y]

/-- A Lie structure on the actual stabilizer, without any connectedness
assumptions on G. -/
theorem metricStabilizerLie (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    let K := polarizedStabilizer A om
    IsCompact (K : Set G.carrier) ∧ ∃ (D : Submodule ℝ G.model) (_ : ChartedSpace D K)
      (_ : LieGroup 𝓘(ℝ,D) ∞ K), ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,G.model) ∞ K.subtype ∧
      ∀ v : D, NzLean.Algebra.RealFormDifferentialExtension.differential D G.model
        K.subtype v = (v : G.model) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let K := polarizedStabilizer A om
  have hK : IsCompact (K : Set G.carrier) := compactInLieGroup A ho hL
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  have hm := (contMDiff_mul 𝓘(ℂ,G.model) ∞ (G := G.carrier)).mdifferentiable (by simp)
  have hB := polarizedImaginaryBound A ho hL c hd hol ha
  have span := stabilizerSpans A ho hL hc c hd hol
  have hD : IsCompl (compactLie c K hK) (imaginary (compactLie c K hK)) := by
    refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr span⟩
    rintro _ hZ ⟨W,hW,rfl⟩
    have hg : c.exp (Complex.I • W) ∈ K := by
      change ∀ t : ℝ, c.exp (t • (Complex.I • W)) ∈ K at hZ
      simpa only [one_smul] using hZ 1
    have hw := imaginaryZero c K hB K hK W hW hg
    change Complex.I • W = 0
    rw [hw,smul_zero]
  exact ⟨hK,compactLie c K hK,polarizedRealSubgroup (G := G) c K hK hd hol di
    (compactLog c K hK hm hol di hD hB)⟩

variable {S X B T : Type} [TopologicalSpace S] [TopologicalSpace X]
  [NormedAddCommGroup B] [ChartedSpace B S] [NormedAddCommGroup T] [ChartedSpace T X]
  {f : X → S} {U : FrameAtlas (evalGroup (polarizedGroup L)) f}

theorem polarizedTransitions [NormedSpace ℂ B] [NormedSpace ℂ T]
    (A : PolarizedAction L (complexFrame G)) (h : RegularFrames ℂ B T Z U) :
    ∃ g, RegularCocycle ℂ B Z U g ∧ ∀ i j, ∀ s ∈ U.U i ∩ U.U j,
      ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,G.model) ∞ ((polarizedModel A).symm ∘ g i j) s := by
  obtain ⟨g,hg⟩ := regular_cocycle h
  refine ⟨g,hg,?_⟩
  intro i j s hs
  apply actionFamilyHol A
  filter_upwards [((U.hU i).inter (U.hU j)).mem_nhds hs] with t ht y
  have hp : ContMDiffAt 𝓘(ℂ,B) ((𝓘(ℂ,B)).prod (𝓘(ℂ,Z))) ∞
      (fun t => (t,y)) t := contMDiffAt_id.prodMk contMDiffAt_const
  simp only [Function.comp_apply,polarizedModel_eval]
  exact (hg.2.2.2 i j t ht y).comp t hp

omit [CompactSpace Y] in
theorem unitaryTransitions [NormedSpace ℝ B] [NormedSpace ℝ T]
    (A : PolarizedAction L (complexFrame G))
    {V : FrameAtlas (evalGroup (unitaryGroup L om)) f} (h : RegularFrames ℝ B T Z V)
    {D : Submodule ℝ G.model} [ChartedSpace D (polarizedStabilizer A om)]
    [LieGroup 𝓘(ℝ,D) ∞ (polarizedStabilizer A om)]
    (hK : IsCompact (polarizedStabilizer A om : Set G.carrier))
    (hi : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,G.model) ∞ (polarizedStabilizer A om).subtype) :
    ∃ g, RegularCocycle ℝ B Z V g ∧ ∀ i j, ∀ s ∈ V.U i ∩ V.U j,
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,D) ∞ ((unitaryModel A om).symm ∘ g i j) s := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let K := polarizedStabilizer A om
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he (g : G.carrier) : pull (A.act g) om = om ↔ ∃ k : K, K.subtype k = g :=
    ⟨fun hg => ⟨⟨_,hg⟩,rfl⟩,by rintro ⟨k,rfl⟩;exact k.property⟩
  let W := A.compactAction K.subtype hi K.subtype_injective he
  obtain ⟨g,hg⟩ := regular_cocycle h
  refine ⟨g,hg,?_⟩
  intro i j s hs
  apply compactActionFamily W
  intro y
  have hp : ContMDiffAt 𝓘(ℝ,B) ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) ∞
      (fun t => (t,y)) s := contMDiffAt_id.prodMk contMDiffAt_const
  change ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Z) ∞
    (fun a => (A.act ((unitaryModel A om).symm (g i j a)).val).e y) s
  simp only [unitaryModel_eval]
  exact (hg.2.2.2 i j s hs y).comp s hp

theorem smoothPolarizedTransitions [NormedSpace ℝ B] [NormedSpace ℝ T]
    (A : PolarizedAction L (complexFrame G)) (h : RegularFrames ℝ B T Z U) :
    ∃ g, RegularCocycle ℝ B Z U g ∧ ∀ i j, ∀ s ∈ U.U i ∩ U.U j,
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,G.model) ∞ ((polarizedModel A).symm ∘ g i j) s := by
  obtain ⟨g,hg⟩ := regular_cocycle h
  refine ⟨g,hg,?_⟩
  intro i j s hs
  apply actionFamilySmooth A
  filter_upwards [((U.hU i).inter (U.hU j)).mem_nhds hs] with t ht y
  have hp : ContMDiffAt 𝓘(ℝ,B) ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) ∞
      (fun t => (t,y)) t := contMDiffAt_id.prodMk contMDiffAt_const
  simp only [Function.comp_apply,polarizedModel_eval]
  exact (hg.2.2.2 i j t ht y).comp t hp

variable [NormedSpace ℝ B] [NormedSpace ℝ T]

/-- A change from an isometric local frame to an original polarized
frame is a smooth G-valued map. -/
theorem mixedTransition (A : PolarizedAction L (complexFrame G)) (h : RegularFrames ℝ B T Z U)
    {V : FrameAtlas (evalGroup (unitaryGroup L om)) f} (k : RegularFrames ℝ B T Z V)
    {i j : S} (g : S → polarizedGroup L)
    (he : ∀ s ∈ U.U i ∩ V.U j, ∀ y, U.j i s (evalGroup _ (g s) y) = V.j j s y) :
    ∀ s ∈ U.U i ∩ V.U j, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,G.model) ∞ ((polarizedModel A).symm ∘ g) s := by
  intro s hs
  apply actionFamilySmooth A
  filter_upwards [((U.hU i).inter (V.hU j)).mem_nhds hs] with t ht y
  have ht' : f (V.j j t y) ∈ U.U i := by rw [V.hov j t ht.2]; exact ht.1
  have hp : ContMDiffAt 𝓘(ℝ,B) ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) ∞
      (fun u => (u,y)) t := contMDiffAt_id.prodMk contMDiffAt_const
  have ha := (h.2.2 i _ ht').comp t ((k.2.1 j t ht.2 y).comp t hp)
  apply ha.congr_of_eventuallyEq
  filter_upwards [((U.hU i).inter (V.hU j)).mem_nhds ht] with u hu
  change (A.act ((polarizedModel A).symm (g u))).e y = U.r i (V.j j u y)
  rw [polarizedModel_eval,← he u hu y,U.hl i _ hu.1]

variable [SecondCountableTopology Y]
  [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S] [PreconnectedSpace S]

/-- Even for a smooth polarized atlas the transition maps are smooth
in the complex Lie group and in the actual metric stabilizer. -/
theorem smoothLieTransitions (A : PolarizedAction L (complexFrame G))
    (h : RegularFrames ℝ B T Z U) (m : RelativeMetric B L U) (s₀ : S) :
    let η := m.form s₀ s₀
    let K := polarizedStabilizer A η
    Realization T m η ∧
    (∃ g, RegularCocycle ℝ B Z U g ∧ ∀ i j, ∀ s ∈ U.U i ∩ U.U j,
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,G.model) ∞ ((polarizedModel A).symm ∘ g i j) s) ∧
    ∃ (E : Submodule ℝ G.model) (_ : ChartedSpace E K) (_ : LieGroup 𝓘(ℝ,E) ∞ K),
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ K.subtype ∧ IsCompact (K : Set G.carrier) ∧
      ∀ V : FrameAtlas (evalGroup (unitaryGroup L η)) f, RegularFrames ℝ B T Z V →
        ∃ k, RegularCocycle ℝ B Z V k ∧ ∀ i j, ∀ s ∈ V.U i ∩ V.U j,
          ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ ((unitaryModel A η).symm ∘ k i j) s := by
  have h₀ := U.hcover s₀
  have hF := m.family s₀
  obtain ⟨hK,E,e,l,hi,_⟩ := metricStabilizerLie A (hF.kahler _ h₀) (hF.polarized _ h₀)
    (hF.scalar_eq _ h₀)
  exact ⟨polarizedAssociatedConverse h m s₀,smoothPolarizedTransitions A h,E,e,l,hi,hK,
    fun _ hv => unitaryTransitions A hv hK hi⟩

/-- The polarized and unitary transition functions are maps to the
actual Lie groups. Smooth changes of local frame intertwine both cocycles. -/
theorem polarizedLieTransitions
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    (A : PolarizedAction L (complexFrame G)) (h : RegularFrames ℂ B T Z U)
    (m : RelativeMetric B L U) (s₀ : S) :
    let η := m.form s₀ s₀
    let K := polarizedStabilizer A η
    Realization T m η ∧ IsCompact (K : Set G.carrier) ∧
    ∃ (E : Submodule ℝ G.model) (_ : ChartedSpace E K) (_ : LieGroup 𝓘(ℝ,E) ∞ K),
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ K.subtype ∧
      ∃ (V : FrameAtlas (evalGroup (unitaryGroup L η)) f)
        (g : S → S → S → polarizedGroup L) (k : S → S → S → unitaryGroup L η)
        (a : S → S → polarizedGroup L),
      RegularFrames ℝ B T Z V ∧ FrameAtlas.Presents B Z V ∧
      RegularCocycle ℂ B Z U g ∧ RegularCocycle ℝ B Z V k ∧
      (∀ i j, ∀ s ∈ U.U i ∩ U.U j,
        ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,G.model) ∞ ((polarizedModel A).symm ∘ g i j) s) ∧
      (∀ i, V.U i ⊆ U.U i ∧ ∀ s ∈ V.U i,
        ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,G.model) ∞ ((polarizedModel A).symm ∘ a i) s ∧
        pull (a i s).val (m.form i s) = η ∧
        ∀ y, U.j i s (evalGroup _ (a i s) y) = V.j i s y) ∧
      ∀ i j, ∀ s ∈ V.U i ∩ V.U j,
        ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ ((unitaryModel A η).symm ∘ k i j) s ∧
        ((unitaryModel A η).symm (k i j s)).val =
          ((polarizedModel A).symm (a i s))⁻¹ * (polarizedModel A).symm (g i j s) *
            (polarizedModel A).symm (a j s) := by
  classical
  let η := m.form s₀ s₀
  let K := polarizedStabilizer A η
  have hr : RegularFrames ℝ B T Z U := by
    refine ⟨fun x => ?_,?_,fun i x hx => ?_⟩
    · have t := h.1 x
      rw [contMDiffAt_iff] at t ⊢
      exact ⟨t.1,t.2.restrict_scalars ℝ⟩
    · intro i s hs y
      let : ChartedSpace (B × Z) (S × Y) := prodChartedSpace B S Z Y
      have t := h.2.1 i s hs y
      rw [← modelWithCornersSelf_prod] at t ⊢
      rw [contMDiffAt_iff] at t ⊢
      exact ⟨t.1,t.2.restrict_scalars ℝ⟩
    · have t := h.2.2 i x hx
      rw [contMDiffAt_iff] at t ⊢
      exact ⟨t.1,t.2.restrict_scalars ℝ⟩
  have h₀ := U.hcover s₀
  have hF := m.family s₀
  obtain ⟨hK,E,e,l,hi,_⟩ := metricStabilizerLie A (hF.kahler _ h₀) (hF.polarized _ h₀)
    (hF.scalar_eq _ h₀)
  obtain ⟨D⟩ := m.corrections η (fun i =>
    ⟨s₀,by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,Matches.refl _ _⟩)
  let V := D.atlas hr
  have hv := D.regular hr
  obtain ⟨g,hg,dg⟩ := polarizedTransitions A h
  obtain ⟨k,hk,dk⟩ := unitaryTransitions A hv hK hi
  let a := fun i s => if hs : s ∈ D.V i then (⟨D.a i s,D.lift i s hs⟩ : polarizedGroup L) else 1
  have av (i s) (hs : s ∈ V.U i) : (a i s).val = D.a i s := by
    unfold a
    rw [dite_eq_left (show s ∈ D.V i from hs)]
  have ae (i s) (hs : s ∈ V.U i) (y : Y) : U.j i s (evalGroup _ (a i s) y) = V.j i s y := by
    change U.j i s ((a i s).val.e y) = _
    rw [av i s hs]
    rfl
  refine ⟨polarizedAssociatedConverse hr m s₀,hK,E,e,l,hi,V,g,k,a,hv,FrameAtlas.presents hv,
    hg,hk,dg,?_,?_⟩
  · intro i
    refine ⟨D.sub i,fun s hs => ⟨mixedTransition A hr hv (i := i) (j := i) (a i)
      (fun t ht => ae i t ht.2) s ⟨D.sub i hs,hs⟩,?_,ae i s hs⟩⟩
    rw [av i s hs]
    exact D.iso i s hs
  · intro i j s hs
    refine ⟨dk i j s hs,?_⟩
    rw [mul_assoc,eq_inv_mul_iff_mul_eq]
    apply A.faithful
    funext y
    simp only [A.mul,unitaryModel_eval,polarizedModel_eval]
    apply (Function.LeftInverse.injective (U.hl i s (D.sub i hs.1)))
    rw [ae i s hs.1,hk.1 i j s hs,hg.1 i j s ⟨D.sub i hs.1,D.sub j hs.2⟩,ae j s hs.2]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
