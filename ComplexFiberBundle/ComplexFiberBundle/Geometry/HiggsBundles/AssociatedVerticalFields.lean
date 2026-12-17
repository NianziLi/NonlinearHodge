import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedFieldData

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold BigOperators
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.Definition55
namespace ComplexFiberBundle.Geometry.HiggsBundles.Assoc58

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S Y : ComplexManifold.{0}}
local notation "IS" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TY" => (ModelWithCorners.tangent IY)
local notation "JY" => 𝓘(ℂ,Y.model)
local instance inducedRealVertical (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier :=
  Submersion.underlyingRealManifold (E := M.model) (X := M.carrier)

/-- On the target of a holomorphic chart, the coordinate vector of a
    transported field is the tangent bundle trivialization of its image. -/
private theorem transformedComponents (e : Y.carrier ≃ Y.carrier)
    (he : MDifferentiable JY JY e) (V : Y.carrier → Y.model)
    (p : Y.carrier) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target) :
    let y := (chartAt Y.model p).symm z
    tangentCoordChange IY y p y (manifoldFiberPushforward (V := Y.model) e V y) =
      fromFiber Y Y e p z (V (fiberPoint Y Y e p z)) := by
  let a := chartAt Y.model p
  let y := a.symm z
  let x := e.symm y
  have hxy : e x = y := e.apply_symm_apply _
  have hy : y ∈ a.source := a.map_target hz
  have hd : MDifferentiableAt IY IY a (e x) := by
    rw [hxy]
    exact ((contMDiffOn_chart (I := IY) (n := ∞) (x := p)).contMDiffAt
      (a.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have he' := mfderiv_real_of_holomorphic (he x)
  change tangentCoordChange IY y p y ((show Y.model →L[ℂ] Y.model from
      mfderiv JY JY e x) (V x)) =
    (show Y.model →L[ℝ] Y.model from mfderiv IY IY (a ∘ e) x) (V x)
  have hc := mfderiv_comp x hd he'.mdifferentiableAt
  have h' : (show Y.model →L[ℝ] Y.model from mfderiv IY IY a (e x)) =
      tangentCoordChange IY y p y := by
    rw [hxy]
    exact mfderiv_chartAt_eq_tangentCoordChange (I := IY) hy
  rw [hc,he'.mfderiv]
  exact (congrArg (fun A : Y.model →L[ℝ] Y.model =>
    A ((show Y.model →L[ℂ] Y.model from mfderiv JY JY e x) (V x))) h').symm

/-- Smoothness in unitary frames gives the coordinate condition of
    Definition 5.5, with no openness condition on the set of parameters. -/
theorem smoothVertical_of_pushforward (M : UnitaryModel S Y) (hne : S.carrier → Nonempty Y.carrier)
    (U : Set S.carrier)
    (V : ∀ s : S.carrier, s ∈ U → (Y.carrier → Y.model))
    (h : ∀ i, ∃ v : S.carrier → (Y.carrier → Y.model),
      (∀ s (hs : s ∈ U), s ∈ M.patch i →
        manifoldFiberPushforward (V := Y.model) (M.e i s) (V s hs) = v s) ∧
      ContMDiffOn IP TY ∞ (fun t : S.carrier × Y.carrier =>
        (⟨t.2,v t.1 t.2⟩ : TangentBundle IY Y.carrier))
        {t | t.1 ∈ U ∩ M.patch i}) :
    SmoothVertical (M.family hne) U V := by
  intro i p
  change Y.carrier at p
  obtain ⟨v,hv,hs⟩ := h i
  let a := chartAt Y.model p
  let D : Set (S.carrier × Y.model) := {q | q.1 ∈ U ∩ M.patch i ∧ q.2 ∈ a.target}
  let g := fun q : S.carrier × Y.model => (q.1,a.symm q.2)
  have hg : ContMDiffOn IP IP ∞ g D :=
    contMDiff_fst.contMDiffOn.prodMk
      (contMDiffOn_chart_symm.comp contMDiff_snd.contMDiffOn (fun _ hq => hq.2))
  let t := fun q : S.carrier × Y.model =>
    (⟨a.symm q.2,v q.1 (a.symm q.2)⟩ : TangentBundle IY Y.carrier)
  have ht : ContMDiffOn IP TY ∞ t D := hs.comp hg (fun _ hq => hq.1)
  let E := trivializationAt Y.model (TangentSpace IY) p
  have he : MapsTo t D E.source := fun q hq => a.map_target hq.2
  refine ⟨fun q => (E (t q)).2,
    ((Bundle.Trivialization.contMDiffOn_iff (IM := IP) (IB := IY) (n := ∞) he).mp ht).2,
    ?_⟩
  intro s hsi z hz
  change tangentCoordChange IY (a.symm z) p (a.symm z) (v s (a.symm z)) =
    fromFiber Y Y (M.e i s) p z (V s hsi.1 (fiberPoint Y Y (M.e i s) p z))
  rw [← hv s hsi.1 hsi.2]
  exact transformedComponents (M.e i s) (M.hol i s hsi.2) (V s hsi.1) p z hz

private theorem complexComponents (p y : Y.carrier) (hy : y ∈ (chartAt Y.model p).source)
    (w : Y.model) :
    tangentCoordChange IY y p y w =
      (show Y.model →L[ℂ] Y.model from mfderiv JY JY (chartAt Y.model p) y) w := by
  have hd := ((contMDiffOn_chart (I := JY) (n := ∞) (x := p)).contMDiffAt
    ((chartAt Y.model p).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h₁ := mfderiv_chartAt_eq_tangentCoordChange (I := IY) hy
  have h₂ := (mfderiv_real_of_holomorphic hd).mfderiv
  exact congrArg (fun D : Y.model →L[ℝ] Y.model => D w) (h₁.symm.trans h₂)

/-- Smooth complex combinations of a fixed finite list of holomorphic
    fields yield a jointly smooth family of tangent vectors. -/
theorem smoothFieldSum {ι : Type} [Fintype ι] (U : Set S.carrier)
    (A : ι → Y.carrier → Y.model) (hA : ∀ j, HolomorphicField Y (A j))
    (c : ι → S.carrier → ℂ) (hc : ∀ j, ContMDiffOn IS 𝓘(ℝ,ℂ) ∞ (c j) U) :
    ContMDiffOn IP TY ∞ (fun t : S.carrier × Y.carrier =>
      (⟨t.2,(∑ j, c j t.1 • A j) t.2⟩ : TangentBundle IY Y.carrier)) {t | t.1 ∈ U} := by
  classical
  let : CompleteSpace Y.model := FiniteDimensional.completeSpace ℂ Y.model
  intro x hx
  apply Bundle.contMDiffWithinAt_totalSpace_iff.mpr
  refine ⟨contMDiff_snd.contMDiffAt.contMDiffWithinAt,?_⟩
  let a := chartAt Y.model x.2
  let B := fun (j : ι) (t : S.carrier × Y.carrier) =>
    c j t.1 • fieldInChart Y x.2 (A j) (a t.2)
  have hB : ∀ j, ContMDiffWithinAt IP IY ∞ (B j) {t | t.1 ∈ U} x := by
    intro j
    have hc' : ContMDiffOn IP 𝓘(ℝ,ℂ) ∞
        (fun t : S.carrier × Y.carrier => c j t.1) {t | t.1 ∈ U} :=
      (hc j).comp contMDiff_fst.contMDiffOn (fun _ h => h)
    have hA' := (differentiableOn_contDiffOn_complex a.open_target
      (hA j x.2)).restrict_scalars ℝ
    have hax : x.2 ∈ a.source := mem_chart_source _ _
    have hA'' := (contMDiffOn_iff_contDiffOn.mpr hA').contMDiffAt
      (a.open_target.mem_nhds (a.map_source hax))
    have ha : ContMDiffAt IP IY ∞ (fun t : S.carrier × Y.carrier => a t.2) x :=
      ((contMDiffOn_chart (I := IY) (n := ∞) (x := x.2)).contMDiffAt
        (a.open_source.mem_nhds hax)).comp x contMDiff_snd.contMDiffAt
    have hsm : ContMDiff 𝓘(ℝ,ℂ × Y.model) IY ∞ (fun t : ℂ × Y.model => t.1 • t.2) :=
      contMDiff_iff_contDiff.mpr (contDiff_fst.smul contDiff_snd)
    exact hsm.contMDiffAt.comp_contMDiffWithinAt x
      ((hc' x hx).prodMk_space ((hA''.comp x ha).contMDiffWithinAt))
  have hs : ∀ F : Finset ι, ContMDiffWithinAt IP IY ∞
      (fun t => ∑ j ∈ F, B j t) {t | t.1 ∈ U} x := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contMDiffWithinAt_const (c := (0:Y.model)) (I := IP) (I' := IY) (n := ∞)
          (s := {t : S.carrier × Y.carrier | t.1 ∈ U}) (x := x))
    | @insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hB i).add ih
  apply (hs Finset.univ).congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds
      (show x.2 ∈ a.source from mem_chart_source _ _)))] with t ht
  change t.2 ∈ a.source at ht
  change tangentCoordChange IY t.2 x.2 t.2 ((∑ j, c j t.1 • A j) t.2) =
    ∑ j, B j t
  rw [complexComponents x.2 t.2 ht]
  let D : Y.model →L[ℂ] Y.model := mfderiv JY JY a t.2
  have hd : ∀ j, fieldInChart Y x.2 (A j) (a t.2) = D (A j t.2) := by
    intro j
    change (show Y.model →L[ℂ] Y.model from mfderiv JY JY a (a.symm (a t.2)))
      (A j (a.symm (a t.2))) = _
    rw [a.left_inv ht]
  change D ((∑ j, c j t.1 • A j) t.2) = _
  simp only [B,Finset.sum_apply,Pi.smul_apply,hd,map_sum,map_smul]

/-- The real version applies in particular to the frames of a real field bundle. -/
theorem smoothRealFieldSum {ι : Type} [Fintype ι] (U : Set S.carrier)
    (A : ι → Y.carrier → Y.model) (hA : ∀ j, HolomorphicField Y (A j))
    (c : ι → S.carrier → ℝ) (hc : ∀ j, SmoothBase S U (c j)) :
    ContMDiffOn IP TY ∞ (fun t : S.carrier × Y.carrier =>
      (⟨t.2,(∑ j, (c j t.1 : ℂ) • A j) t.2⟩ : TangentBundle IY Y.carrier)) {t | t.1 ∈ U} := by
  apply smoothFieldSum U A hA (fun j s => (c j s : ℂ))
  intro j
  have hi : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun r : ℝ => (r:ℂ)) :=
    contMDiff_iff_contDiff.mpr Complex.ofRealCLM.contDiff
  exact (hi.contMDiffOn (s := Set.univ)).comp (hc j) (fun _ _ => Set.mem_univ _)

private theorem holomorphicCombination {ι : Type} [Fintype ι]
    (A : ι → Y.carrier → Y.model) (hA : ∀ j, HolomorphicField Y (A j)) (c : ι → ℂ) :
    HolomorphicField Y (∑ j, c j • A j) := by
  intro p
  have h : DifferentiableOn ℂ (fun z => ∑ j, c j • fieldInChart Y p (A j) z)
      (chartAt Y.model p).target := by
    exact DifferentiableOn.fun_sum (fun j _ => (hA j p).const_smul (c j))
  apply h.congr
  intro z _
  let y := (chartAt Y.model p).symm z
  let D : Y.model →L[ℂ] Y.model := mfderiv JY JY (chartAt Y.model p) y
  change D ((∑ j, c j • A j) y) = ∑ j, c j • D (A j y)
  simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]

/-- Construct a relatively holomorphic field from its local expansions in
    centered unitary charts. Its value is definitionally the supplied linear map. -/
def UnitaryModel.higgs (M : UnitaryModel S Y) (hne : S.carrier → Nonempty Y.carrier)
    (V : ∀ _ : S.carrier, S.model →ₗ[ℂ] (Y.carrier → Y.model))
    {ι : Type} [Fintype ι] (A : ι → Y.carrier → Y.model)
    (hA : ∀ j, HolomorphicField Y (A j)) (a : S.carrier → ι → ScalarForm S)
    (hc : ∀ i j p u, SmoothBase S (M.patch i ∩ (chartAt S.model p).source)
      (fun s => a i j s (baseVector S p s u)))
    (he : ∀ i s, s ∈ M.patch i → ∀ v : S.model,
      manifoldFiberPushforward (V := Y.model) (M.e i s) (V s v) =
        ∑ j, a i j s v • A j)
    (centered : ∀ s, M.e s s = Equiv.refl _) :
    RelativeHiggs (M.family hne) where
  value := fun s => V s
  holomorphic s v := by
    have h := he s s (M.covers s) v
    rw [centered] at h
    have hi : manifoldFiberPushforward (V := Y.model)
        (Equiv.refl Y.carrier) (V s v) = V s v := by
      funext y
      change (show Y.model →L[ℂ] Y.model from mfderiv JY JY id y) (V s v y) = _
      rw [mfderiv_id]
      rfl
    change HolomorphicField Y (V s v)
    rw [hi] at h
    rw [h]
    exact holomorphicCombination A hA (fun j => a s j s v)
  smooth p u := by
    apply smoothVertical_of_pushforward M hne (chartAt S.model p).source
      (fun s _ => V s (baseVector S p s u))
    intro i
    let c := fun j s => a i j s (baseVector S p s u)
    refine ⟨fun s => ∑ j, c j s • A j,fun s _ hi => he i s hi _,?_⟩
    rw [Set.inter_comm]
    exact smoothFieldSum _ A hA c (fun j => hc i j p u)

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
