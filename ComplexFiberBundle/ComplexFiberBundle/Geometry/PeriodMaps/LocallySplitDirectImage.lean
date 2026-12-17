import ComplexFiberBundle.Geometry.PeriodMaps.HolomorphicGermFrame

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
open CechEstimate Equations

variable {I D E X S : Type} [Fintype I] [TopologicalSpace X] [TopologicalSpace S]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  {f : X → S} {s : S} {U : Opens X}

open NonlinearHodge.PaperGeometry
namespace MovingData
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  {W : CoverDolbeault.OpenCover X X}
  (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1))
  (hk : k.InverseHolomorphic)
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S} {p : Code (oxCoeff D X) (preOpen hf.continuous V)}
  {q : I → Code (oxCoeff D X) (preOpen hf.continuous V)}

open LocalSheaf
variable (family : SmoothProjectiveCurves f) {U' : Opens S}

/-- The generators of a free module defined on any subopen by the same
fixed locally constant cocycles. -/
def generated (h : U' ≤ V) (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    oxModule D E hf U' := by
  classical
  let x : ∀ t, oxGerm E D hf t := fun t =>
    if ht : t ∈ V then codeGerm hf ht (imageCode hf a) else 0
  have he (t : S) (ht : t ∈ V) : x t = codeGerm hf ht (imageCode hf a) := dite_eq_left ht
  refine ⟨fun t => codeGerm hf (h t.property) (imageCode hf a),fun t => ?_⟩
  exact ⟨x,⟨V,h t.property,clQ (imageCode hf a),he⟩,
    Eventually.of_forall fun y hy => (he y (h hy)).symm⟩

def lifted (h : U' ≤ V) (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    flatModule E family U' := by
  classical
  let x : ∀ t, holomorphic E (productsOfCurve family) t := fun t =>
    if ht : t ∈ V then flatCodeGerm hf family ht a else 0
  have he (t : S) (ht : t ∈ V) : x t = flatCodeGerm hf family ht a := dite_eq_left ht
  refine ((eta_iso E (productsOfCurve family)).onOpen U').symm ?_
  refine ⟨fun t => flatCodeGerm hf family (h t.property) a,fun t => ?_⟩
  exact ⟨x,⟨V,h t.property,clQ ((flatToInv E hf.continuous).mapCode a),he⟩,
    Eventually.of_forall fun y hy => (he y (h hy)).symm⟩

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem lifted_image (h : U' ≤ V) (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    hodgeLinear D E family hf U' (lifted hf family h a) = generated hf h a := by
  unfold lifted hodgeLinear
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

def combineSection {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (z : I → M) :
    (I → R) →ₗ[R] M where
  toFun b := ∑ i, b i • z i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,
    RingHom.id_apply]

def onOpen (h : U' ≤ V) (a : I → Code (complexCoeff X) (preOpen hf.continuous V)) :
    (I → ↥((ring_O E).sectionRing U')) →ₗ[(ring_O E).sectionRing U'] oxModule D E hf U' :=
  combineSection (fun i => generated hf h (a i))

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem onOpen_apply (h : U' ≤ V) (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (b : I → ↥((ring_O E).sectionRing U')) (t : ↥U') :
    (onOpen hf h a b).val t = germFrame hf (h t.property)
      (fun i => imageCode hf (a i)) (fun i => (b i).val t) := by
  let ev : oxModule D E hf U' →+ oxGerm E D hf t.val :=
    { toFun := fun u => u.val t
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ i, b i • generated hf h (a i)) = _
  rw [map_sum]
  rfl

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem onOpen_bijective (h : U' ≤ V)
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (hb : ∀ t, ∀ ht : t ∈ V,
      Function.Bijective (germFrame hf ht (fun i => imageCode hf (a i)))) :
    Function.Bijective (onOpen hf h a) := by
  classical
  constructor
  · intro b c he
    funext i
    apply Subtype.ext
    funext t
    have e := congrArg (fun u : oxModule D E hf U' => u.val t) he
    change (onOpen hf h a b).val t = (onOpen hf h a c).val t at e
    rw [onOpen_apply,onOpen_apply] at e
    exact congrFun ((hb t.val (h t.property)).injective e) i
  intro y
  choose b hb' using fun t : ↥U' => (hb t.val (h t.property)).surjective (y.val t)
  have H (i : I) : (fun t => b t i) ∈ (ring_O E).sectionRing U' := by
    intro t
    choose c hc hc' using fun j => (good_O E).full t.val (b t j)
    let x : I → ∀ t, oxGerm E D hf t := fun j t =>
      if ht : t ∈ V then codeGerm hf ht (imageCode hf (a j)) else 0
    have hx (j : I) (r : S) (hr : r ∈ V) :
        x j r = codeGerm hf hr (imageCode hf (a j)) := dite_eq_left hr
    have hr (j : I) : oxReg E D hf t.val (x j) :=
      ⟨V,h t.property,clQ (imageCode hf (a j)),hx j⟩
    obtain ⟨v,hv,he⟩ := y.property t
    have ee : ∑ j, c j t.val • x j t.val = v t.val := by
      apply Eq.trans _ (he.self_of_nhds t.property)
      apply Eq.trans _ (hb' t)
      exact Finset.sum_congr rfl fun j _ =>
        congrArg₂ (· • ·) (hc' j) (hx j t.val (h t.property))
    have hg := (good_ox E D hf).separated (regular_sum hf c hc x hr) hv ee
    refine ⟨c i,hc i,?_⟩
    filter_upwards [hg,he] with r h₁ h₂
    intro h₃
    have he' : germFrame hf (h h₃) (fun j => imageCode hf (a j)) (fun j => c j r) =
        y.val ⟨r,h₃⟩ := by
      apply Eq.trans _ (h₂ h₃).symm
      apply Eq.trans _ h₁
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (c j r • ·) (hx j r (h h₃)).symm
    exact congrFun ((hb r (h h₃)).injective ((hb' ⟨r,h₃⟩).trans he'.symm)) i
  refine ⟨fun i => ⟨_,H i⟩,?_⟩
  apply Subtype.ext
  funext t
  rw [onOpen_apply]
  exact hb' t

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem splitting (h : U' ≤ V)
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (hb : Function.Bijective (onOpen hf h a)) :
    ∃ l : oxModule D E hf U' →ₗ[(ring_O E).sectionRing U'] flatModule E family U',
      Function.RightInverse l (hodgeLinear D E family hf U') := by
  let e := LinearEquiv.ofBijective (onOpen hf h a) hb
  let L : (I → ↥((ring_O E).sectionRing U')) →ₗ[(ring_O E).sectionRing U']
      flatModule E family U' := combineSection (fun i => lifted hf family h (a i))
  refine ⟨L.comp e.symm.toLinearMap,fun y => ?_⟩
  change hodgeLinear D E family hf U' (∑ i, (e.symm y i) • lifted hf family h (a i)) = y
  rw [map_sum]
  simp only [map_smul,lifted_image]
  exact e.apply_symm_apply y

open NonlinearHodge.PaperGeometry.Submersion
variable (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

include surj dim in
/-- A single finite family of actual locally constant representatives
simultaneously trivializes the structure-sheaf direct image on every subopen
and gives a splitting of the Hodge map there. The input includes no
cohomological finiteness, local freeness, or base change hypothesis. -/
theorem locally_split_direct_image (s : S) :
    Function.Surjective (analyticToOxLinear E D hf (productsOfCurve family) s) ∧
    ∃ (V : Opens S) (n : ℕ) (a : Fin n → Code (complexCoeff X) (preOpen hf.continuous V)),
      s ∈ V ∧
      (∀ t, ∀ ht : t ∈ V, Function.Bijective
        (germFrame hf ht (fun i => imageCode hf (a i)))) ∧
      ∀ B : Opens S, ∀ h : B ≤ V, Function.Bijective (onOpen hf h a) ∧
        (∃ l : oxModule D E hf B →ₗ[(ring_O E).sectionRing B] flatModule E family B,
          Function.RightInverse l (hodgeLinear D E family hf B)) ∧
        ∀ u : flatModule E family B, u ∈ LinearMap.ker (hodgeLinear D E family hf B) ↔
          ∃! w : RelativeDifferential.Omega D E f (preOpen hf.continuous B),
            periods D E family hf surj dim B w = u := by
  obtain ⟨W,k,hk⟩ := holomorphic_submersion_atlas (V := Coord 1)
    (hf.mdifferentiable (by simp)) surj (by simpa [Coord] using dim)
  obtain ⟨V,n,a,hs,hb⟩ := holomorphic_frames k hk hf surj dim family s
  refine ⟨coefficient_surjective k hk hf surj dim family s,V,n,a,hs,fun t ht =>
    (hb t ht).2,fun B h => ?_⟩
  have he := onOpen_bijective hf h a (fun t ht => (hb t ht).2)
  exact ⟨he,splitting hf family h a he,periods_kernel_linear D E family hf surj dim B⟩

end MovingData
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
