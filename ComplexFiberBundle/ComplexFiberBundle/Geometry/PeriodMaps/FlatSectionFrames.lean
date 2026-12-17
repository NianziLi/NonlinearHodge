import ComplexFiberBundle.Geometry.PeriodMaps.SimultaneousFrames

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

open MovingData
variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {s : S} {V : Opens S} [Fintype I]

variable {U' : Opens S}

abbrev hSection (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    (family : SmoothProjectiveCurves f) (U : Opens S) :=
  (module_H E (productsOfCurve family)).sectionModule (ring_O E) U

def onSource (h : U' ≤ V) (a : I → Code (complexCoeff X) (preOpen hf.continuous V)) :
    (I → ↥((ring_O E).sectionRing U')) →ₗ[(ring_O E).sectionRing U'] flatModule E family U' :=
  combineSection (fun i => lifted hf family h (a i))

def onHol (h : U' ≤ V) (a : I → Code (complexCoeff X) (preOpen hf.continuous V)) :
    (I → ↥((ring_O E).sectionRing U')) →ₗ[(ring_O E).sectionRing U'] hSection E family U' :=
  ((eta_iso E (productsOfCurve family)).onOpen U').toLinearMap.comp (onSource hf family h a)

theorem onHol_apply (h : U' ≤ V) (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (b : I → ↥((ring_O E).sectionRing U')) (t : ↥U') :
    (onHol hf family h a b).val t = coordinates hf family (h t.property) a
      (fun i => (b i).val t) := by
  let ev : hSection E family U' →+ holomorphic E (productsOfCurve family) t.val :=
    { toFun := fun u => u.val t
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (((eta_iso E (productsOfCurve family)).onOpen U')
    (∑ i, b i • lifted hf family h (a i))) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold lifted
  rw [map_smul,LinearEquiv.apply_symm_apply]
  rfl
theorem sumRegular (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S] (a : I → ∀ t, AnalyticStalk E t) (ha : ∀ i, OReg E s (a i))
    (x : I → ∀ t, holomorphic E (productsOfCurve family) t) (hx : ∀ i, HReg E (productsOfCurve family) s (x i)) :
    HReg E (productsOfCurve family) s (fun t => ∑ i, a i t • x i t) := by
  classical
  suffices h : ∀ A : Finset I, HReg E (productsOfCurve family) s (fun t => ∑ i ∈ A, a i t • x i t) from
    h Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (module_H E (productsOfCurve family)).zero s
  | @insert i A hi h =>
    simp only [Finset.sum_insert hi]
    exact (module_H E (productsOfCurve family)).add s _ _ ((module_H E (productsOfCurve family)).smul s _ _ (ha i) (hx i)) h

theorem onHol_bijective (h : U' ≤ V)
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (hb : ∀ t, ∀ ht : t ∈ V,
      Function.Bijective (coordinates hf family ht a)) :
    Function.Bijective (onHol hf family h a) := by
  classical
  constructor
  · intro b c he
    funext i
    apply Subtype.ext
    funext t
    have e := congrArg (fun u : hSection E family U' => u.val t) he
    change (onHol hf family h a b).val t = (onHol hf family h a c).val t at e
    rw [onHol_apply,onHol_apply] at e
    exact congrFun ((hb t.val (h t.property)).injective e) i
  intro y
  choose b hb' using fun t : ↥U' => (hb t.val (h t.property)).surjective (y.val t)
  have H (i : I) : (fun t => b t i) ∈ (ring_O E).sectionRing U' := by
    intro t
    choose c hc hc' using fun j => (good_O E).full t.val (b t j)
    let x : I → ∀ t, holomorphic E (productsOfCurve family) t := fun j t =>
      if ht : t ∈ V then flatCodeGerm hf family ht (a j) else 0
    have hx (j : I) (r : S) (hr : r ∈ V) :
        x j r = flatCodeGerm hf family hr (a j) := dite_eq_left hr
    have hr (j : I) : HReg E (productsOfCurve family) t.val (x j) :=
      ⟨V,h t.property,clQ ((flatToInv E hf.continuous).mapCode (a j)),hx j⟩
    obtain ⟨v,hv,he⟩ := y.property t
    have ee : ∑ j, c j t.val • x j t.val = v t.val := by
      apply Eq.trans _ (he.self_of_nhds t.property)
      apply Eq.trans _ (hb' t)
      exact Finset.sum_congr rfl fun j _ =>
        congrArg₂ (· • ·) (hc' j) (hx j t.val (h t.property))
    have hg := (good_H E (productsOfCurve family)).separated (sumRegular family E c hc x hr) hv ee
    refine ⟨c i,hc i,?_⟩
    filter_upwards [hg,he] with r h₁ h₂
    intro h₃
    have he' : coordinates hf family (h h₃) a (fun j => c j r) =
        y.val ⟨r,h₃⟩ := by
      apply Eq.trans _ (h₂ h₃).symm
      apply Eq.trans _ h₁
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (c j r • ·) (hx j r (h h₃)).symm
    exact congrFun ((hb r (h h₃)).injective ((hb' ⟨r,h₃⟩).trans he'.symm)) i
  refine ⟨fun i => ⟨_,H i⟩,?_⟩
  apply Subtype.ext
  funext t
  rw [onHol_apply]
  exact hb' t

theorem onSource_bijective (h : U' ≤ V)
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (hb : ∀ t, ∀ ht : t ∈ V, Function.Bijective (coordinates hf family ht a)) :
    Function.Bijective (onSource hf family h a) := by
  let e := (eta_iso E (productsOfCurve family)).onOpen U'
  have he : ⇑(onSource hf family h a) = e.symm ∘ (onHol hf family h a) := by
    funext b
    exact (e.symm_apply_apply _).symm
  rw [he]
  exact e.symm.bijective.comp (onHol_bijective hf family h a hb)

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
