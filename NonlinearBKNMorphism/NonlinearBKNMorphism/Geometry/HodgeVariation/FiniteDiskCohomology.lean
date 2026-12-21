import NonlinearBKNMorphism.Geometry.HodgeVariation.CompactCocycleRemainder
import NonlinearBKNMorphism.Geometry.HodgeVariation.SolveHolomorphicOverlapEquations
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A finite dimensional choice of complementary parameters is made
after proving compactness, not imposed on the application. -/
theorem choose_parameters (D : X →L[ℂ] E)
    (h : FiniteDimensional ℂ (E ⧸ LinearMap.range D.toLinearMap)) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧
      IsCompl (LinearMap.range D.toLinearMap) V ∧
      Function.Surjective (fun z : X × V => D z.1 + z.2.val) ∧
      (Function.Injective D → Function.Injective (fun z : X × V => D z.1 + z.2.val)) := by
  let R := LinearMap.range D.toLinearMap
  let _ : FiniteDimensional ℂ (E ⧸ R) := h
  obtain ⟨V,hV⟩ := Submodule.exists_isCompl R
  have h₀ (z : E) (hr : z ∈ R) (hv : z ∈ V) : z = 0 :=
    Submodule.disjoint_def.mp hV.disjoint z hr hv
  let L := R.mkQ.comp V.subtype
  have hl : Function.Injective L := by
    intro x y hxy
    have h₁ : L (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    have h₂ := (Submodule.Quotient.mk_eq_zero R).mp
      (show Submodule.Quotient.mk (x.val-y.val) = (0:E ⧸ R) from h₁)
    exact Subtype.ext (sub_eq_zero.mp (h₀ _ h₂ (V.sub_mem x.property y.property)))
  refine ⟨V,FiniteDimensional.of_injective L hl,hV,?_,?_⟩
  · intro y
    have hy : y ∈ R ⊔ V := by rw [hV.sup_eq_top];exact Submodule.mem_top
    obtain ⟨r,⟨x,hx⟩,v,hv,he⟩ := Submodule.mem_sup.mp hy
    exact ⟨(x,⟨v,hv⟩),(congrArg (· + v) (show D x = r from hx)).trans he⟩
  · intro hi
    rintro ⟨x,u⟩ ⟨y,v⟩ hxy
    change D x + u.val = D y + v.val at hxy
    have he : D x - D y = v.val-u.val := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm v.val]; exact hxy
    have hr : v.val-u.val ∈ R := by
      rw [← he,← map_sub]
      exact ⟨_,rfl⟩
    have hv : v = u := Subtype.ext
      (sub_eq_zero.mp (h₀ _ hr (V.sub_mem v.property u.property)))
    subst v
    exact Prod.ext (hi (add_right_cancel hxy)) rfl

variable {ι : Type} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
  {κ : Type*} [Fintype κ] [CompleteSpace E]

/-- Finite dimensional cohomology for a complete space of
holomorphic cocycles on compact overlap pieces. -/
theorem finite_cocycles (D : (ι → DiskAlgebra) →L[ℂ] E)
    (R : κ → Row ι E) (P : ∀ i, J i → Piece E)
    (hu : ∀ i z, z ∈ Disk → ∑ j, (P i j).χ z = 1)
    (hd : ∀ k, (R k).Equation D)
    (hj : ∀ k j, (R k).Compatible (P (R k).i j))
    (hb : ∀ u, ‖u‖ ≤ ‖fun k => (R k).read u‖) :
    (∃ T : E →L[ℂ] (ι → DiskAlgebra), IsCompactOperator (remainder T D)) ∧
    FiniteDimensional ℂ (E ⧸ LinearMap.range D.toLinearMap) := by
  choose Q hQ using fun i => Patching.family (fun j => (P i j).patch) Finset.univ
  let T := assemble Q
  let B := ContinuousLinearMap.pi (fun k => (R k).read)
  have hB : AntilipschitzWith 1 B := by
    apply B.antilipschitz_of_bound
    intro v
    rw [NNReal.coe_one,one_mul]
    exact hb v
  have hc : IsCompactOperator (B.comp (remainder T D)) :=
    compact_pi (fun k => (R k).read.comp (remainder T D))
      (fun k => (R k).compact_row hu hQ (hd k) (hj k))
  obtain ⟨K,hK,hf⟩ := hc
  have ht : IsCompactOperator (remainder T D) :=
    ⟨B ⁻¹' K,(hB.isClosedEmbedding B.uniformContinuous).isCompact_preimage hK,hf⟩
  refine ⟨⟨T,ht⟩,?_⟩
  let L := LinearMap.range (D.comp T).toLinearMap
  let M := LinearMap.range D.toLinearMap
  let _ : FiniteDimensional ℂ (E ⧸ L) := composite_cokernel T D ht
  have h : L ≤ M := by rintro y ⟨v,rfl⟩; exact ⟨T v,rfl⟩
  let π := L.mapQ M LinearMap.id h
  apply Module.Finite.of_surjective π
  intro y
  obtain ⟨u,hu'⟩ := M.mkQ_surjective y
  exact ⟨L.mkQ u,hu'⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
