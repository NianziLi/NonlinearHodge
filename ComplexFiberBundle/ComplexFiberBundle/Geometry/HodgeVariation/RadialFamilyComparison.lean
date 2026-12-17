import ComplexFiberBundle.Geometry.HodgeVariation.RadialClassification
import ComplexFiberBundle.Geometry.HodgeVariation.ActualModelPullback
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedManifoldBase

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.BundleTypes.AllModels

section Representation
variable {W : Type u} [TopologicalSpace W] [ChartedSpace Plane W] (o : SurfaceOrientation W)
  {T : Type v} {Z : Type u} [TopologicalSpace Z] {p : Z → T}
  [∀ t, ChartedSpace ℂ (MarkedGluing.Fiber p t)]

def chosen (b : ↥(smoothClasses.{u,u} o)) := Classical.choose b.property

theorem chosen_spec (b : ↥(smoothClasses.{u,u} o)) :
    DirectMark o (chosen o b).mark ∧ classOf o (chosen o b) = b.val :=
  Classical.choose_spec b.property

theorem comparison_rep
    {φ : T → ↥(smoothClasses.{u,u} o)}
    {F : Z ≃ MarkedGluing.Pullback (MarkedPoints.forget o) (Subtype.val ∘ φ)}
    (hx : ∀ t, ComplexAtlas (MarkedGluing.Fiber p t)) (m : ∀ t, W ≃ₜ MarkedGluing.Fiber p t)
    (he : Matches o hx m (Subtype.val ∘ φ) F) :
    ∃ k : ∀ t, Iso o (chosen o (φ t)) (MarkedPoints.curve hx m t),
      ∀ t x, (F ((k t).e x).val).val.2 = pointOf o (chosen o (φ t)) x := by
  have aux (t : T) : ∃ i : Iso o (chosen o (φ t)) (MarkedPoints.curve hx m t),
      ∀ x, (F (i.e x).val).val.2 = pointOf o (chosen o (φ t)) x := by
    obtain ⟨C,hC,j,hj⟩ := he.2 t
    obtain ⟨k⟩ := class_eq.mp ((chosen_spec o (φ t)).2.trans hC.symm)
    refine ⟨k.trans j.symm,fun x => (hj ((k.trans j.symm).e x)).trans ?_⟩
    exact point_eq.mpr ⟨k.symm,by
      change k.e.symm (j.e (j.e.symm (k.e x))) = x
      rw [j.e.apply_symm_apply,k.e.symm_apply_apply]⟩
  exact ⟨fun t => (aux t).choose,fun t => (aux t).choose_spec⟩

end Representation

universe l₁ l₂ l₃ l₄ l₅ l₆ l₇

/-- The family quotient statement uses all actually realizable bundle
models, allowing an independent model and numbering in every type.
Its target is tested by the quotient plots of the marked families. -/
def FamilyComparison {Q U B : Type*} [TopologicalSpace Q] [TopologicalSpace U]
    [TopologicalSpace B] {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    (D : OrbitDefect.Charts Q (Fin 2 → ℝ) Q) (M : ComplexBase U) (N : ComplexBase B)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ Q) : Prop :=
  ∀ {G : Type l₄} {Z : Type l₅} {η : Type l₆} {ι : Type l₇} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {H : OrbitDefect.Charts G Z η} {e : η} (hg : ComplexSemisimple H e)
    (c : B → ι → OpenPartialHomeomorph Q ℂ),
    (∀ t : U, ∀ P : Model.{l₁,l₂,l₃} (markedSurface (a t) D) H,
      ∃! δ : Model.Index.{l₁,l₂,l₃} D hg, SmoothIsom P.A (moved hg a δ t).A) ∧
    (∀ δ : Model.Index.{l₁,l₂,l₃} D hg, PlotOpen (sourcePlots hg c φ a M) {x | x.1 = δ} ∧
      PlotOpen (targetPlots hg c N) {x | x.1 = δ}) ∧
    (∀ T q, sourcePlots.{l₁,l₂,l₃} (D := D) hg c φ a M T q →
      targetPlots hg c N T (fun t => AllModels.compare hg c φ a (q t))) ∧
    (∀ x : (Σ δ : Model.Index.{l₁,l₂,l₃} D hg, src hg c φ a δ),
      let y := allEquiv hg c φ a x
      y.1 = x.1 ∧ y.2.val.2 = x.2.1 ∧
      (AllModels.compare hg c φ a x).2 = y.2.val.1 ∧
      (AllModels.compare hg c φ a x).2.1 = φ x.2.1 ∧
      (AllModels.compare hg c φ a x).2.2.val.val =
        (markedClassEquiv (a x.2.1) (Model.representative x.1).A (c (φ x.2.1)) H e (ℂ × Z)).symm
          x.2.2.val.val) ∧
    ∀ t : U, let J := atEquiv.{l₁,l₂,l₃} (D := D) hg c φ a t
      (∀ T q, sourceFiberPlots hg c φ a t T q →
        targetFiberPlots hg c (φ t) T (fun z => J (q z))) ∧
      (∀ T q, targetFiberPlots hg c (φ t) T q →
        sourceFiberPlots hg c φ a t T (fun z => J.symm (q z)))

theorem comparison_for_family {Q U B : Type*} [TopologicalSpace Q] [TopologicalSpace U]
    [TopologicalSpace B] {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    (D : OrbitDefect.Charts Q (Fin 2 → ℝ) Q) {M : ComplexBase U} {N : ComplexBase B}
    {φ : U → B} (hφ : ComplexBase.Hol M N φ) (a : ∀ t, Y t ≃ₜ Q) :
    FamilyComparison.{l₁,l₂,l₃,l₄,l₅,l₆,l₇} D M N φ a := by
  intro G Z η ι _ _ _ _ _ _ H e hg c
  exact comparison_actual hg c φ a hφ

/-- The actual classifying map of the projective family and the comparison
in family quotient plots attached to the induced curve isomorphisms. -/
theorem radial_family_comparison (s : S) (g : ℕ) (hg : 2 ≤ g)
    (genus : ∀ t, HasGenus (CurveFiber f t) g) :
    let hn := Common.fiber_nonempty (f := f) (fun t => ⟨g,hg,genus t⟩)
    let _ := charts A hn s
    let _ := smoothCharts (CurveFiber f s)
    let o := orientation (atlas A hn s)
    let V := Fin (3*g-3) → ℂ
    let L := V × ℂ
    let W := Base (A.baseDimension s)
    let P := A.localChart s
    ∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,u} o))
      (_cb : ChartedSpace V ↥(smoothClasses.{u,u} o))
      (_tt : TopologicalSpace (TotalSpace.{u,u} o))
      (_ct : ChartedSpace L (TotalSpace.{u,u} o))
      (_hm : IsManifold 𝓘(ℂ,V) 1 ↥(smoothClasses.{u,u} o)),
      T2Space ↥(smoothClasses.{u,u} o) ∧
      T2Space (TotalSpace.{u,u} o) ∧ IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,u} o) ∧
      ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,u} o) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : W) r ⊆ P.e.target ∧
      ∃ (oU : IsOpen (P.neighborhood r)) (hs : s ∈ P.neighborhood r)
        (T : ProductChart P.charts r) (M : Marking f s (P.neighborhood r)),
        P.Realizes hs T M.chart ∧ (∀ x, M.fiber ⟨s,hs⟩ x = x) ∧
        let U := P.neighborhood r
        let R := openFamily A hn U oU
        let n := open_nonempty f hn U
        let hd := common_dimension A hn oU
        let _ := baseCharts R hd
        let _ := totalCharts R hd
        let _ := charts R n
        (∃! φ : ↥U → ↥(smoothClasses.{u,u} o), ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 φ ∧
          ∃! e, MarkedIso W (W × ℂ) L (atlas R n) (marking M) φ e) ∧
        ∀ (φ : ↥U → ↥(smoothClasses.{u,u} o)) (_hφ : ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 φ)
          (e : ↥(f ⁻¹' U) ≃ₜ MarkedGluing.Pullback (base o) φ),
          MarkedIso W (W × ℂ) L (atlas R n) (marking M) φ e →
          ∃ k : ∀ t, Iso o (chosen o (φ t)) (MarkedPoints.curve (atlas R n) (marking M) t),
            (∀ t x, (e ((k t).e x).val).val.2.val = pointOf o (chosen o (φ t)) x) ∧
            FamilyComparison.{l₁,l₂,l₃,l₄,l₅,l₆,l₇}
              (surfaceAtlas (atlas A hn s)) (Common.base R)
              (manifoldBase ↥(smoothClasses.{u,u} o) (3*g-3)) φ
              (Y := fun t => CurveFiber f t.val)
              (fun t => (((chosen o (φ t)).mark.trans (k t).e).trans (openFiber f U t)).symm) := by
  intro hn cX cSurf o V L W P
  obtain ⟨tb,cb,tt,ct,hb,hb',ht,ht',hp,r,hr,he,oU,hs,T,M,hM,hfix,hc⟩ :=
    radial_classification A s g hg genus
  refine ⟨tb,cb,tt,ct,hb',hb,ht,ht',hp,r,hr,he,oU,hs,T,M,hM,hfix,hc,?_⟩
  intro φ hφ e he
  let U := P.neighborhood r
  let R := openFamily A hn U oU
  let n := open_nonempty f hn U
  let hd := common_dimension A hn oU
  let _ := baseCharts R hd
  let _ := totalCharts R hd
  let _ := charts R n
  obtain ⟨k,hk⟩ := comparison_rep o (φ := φ) (atlas R n) (marking M) he.1
  exact ⟨k,hk,comparison_for_family _ (base_hol R hd hφ)
    (fun t => (((chosen o (φ t)).mark.trans (k t).e).trans (openFiber f U t)).symm)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
