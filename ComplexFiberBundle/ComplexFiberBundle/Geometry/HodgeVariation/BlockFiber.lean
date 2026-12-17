import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.BlockSection
import ComplexFiberBundle.Geometry.HodgeVariation.SliceNijenhuis
noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G E P S ι κ η Z F : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {H : Charts G Z η} {e : η} {A : Atlas P E S G ι}
    {U : Set (Coord n)} {c : Coord n → κ → OpenPartialHomeomorph S ℂ}
    {u : Coord n → FixedTensor ι E Z}


private def zeroProduct (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃L[ℝ] (Coord 0 × E) where
  toFun p := (0,p)
  invFun := Prod.snd
  map_add' _ _ := Prod.ext (zero_add _).symm rfl
  map_smul' _ _ := Prod.ext (smul_zero _).symm rfl
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  continuous_toFun := continuous_const.prodMk continuous_id
  continuous_invFun := continuous_snd

/-- Remove the trivial base from a fixed pair's adapted chart. -/
theorem fiber_chart {v : FixedTensor ι E Z} (hv : fixedPair A H e F v)
    {i : ι} {x : E} (hx : x ∈ (A.c i).target) :
    (∀ w, v.J i x (v.J i x w) = -w) ∧
    ∃ C : OpenPartialHomeomorph E (Coord 0 × F), x ∈ C.source ∧
      ∀ y ∈ C.source, ContDiffAt ℝ ∞ C y ∧ ContDiffAt ℝ ∞ C.symm (C y) ∧
        ∀ w, fderiv ℝ C y (v.J i y w) = Complex.I • fderiv ℝ C y w := by
  obtain ⟨D,_⟩ := hv.1.coordinates 0 (mem_univ _) i x hx
  let L := zeroProduct E
  let C := L.toHomeomorph.transOpenPartialHomeomorph D.chart
  refine ⟨?_,C,D.mem,?_⟩
  · intro w
    simpa only [total,smul_zero,map_zero,zero_add,Prod.snd_neg] using
      congrArg Prod.snd (D.square (0,w))
  intro y hy
  have hh : L y ∈ D.chart.source := hy
  have hc := D.smooth.contDiffAt (D.chart.open_source.mem_nhds hh)
  have hd := D.inverseSmooth.contDiffAt (D.chart.open_target.mem_nhds
    (D.chart.map_source hh))
  refine ⟨hc.comp y L.contDiff.contDiffAt,
    L.symm.contDiff.contDiffAt.comp _ hd,?_⟩
  intro w
  have hder : HasFDerivAt C
      ((fderiv ℝ D.chart (L y)).comp L.toContinuousLinearMap) y :=
    (hc.differentiableAt (by simp)).hasFDerivAt.comp y L.hasFDerivAt
  rw [hder.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  have hs := D.complexStructure _ hh (0,w)
  change fderiv ℝ D.chart (L y) (0,v.J i y w) =
    Complex.I • fderiv ℝ D.chart (L y) (0,w)
  simp only [total,smul_zero,map_zero,zero_add] at hs
  exact hs

theorem model_equiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (d : X ≃ₗ[ℝ] Y) : ∃ m : ℕ, Nonempty (X ≃L[ℝ] Coord m) := by
  let _ : FiniteDimensional ℝ Y := FiniteDimensional.of_surjective d.toLinearMap d.surjective
  let _ : FiniteDimensional ℂ Y := Module.Finite.of_restrictScalars_finite ℝ ℂ Y
  refine ⟨Module.finrank ℂ Y,?_⟩
  let b : Y ≃ₗ[ℂ] Coord (Module.finrank ℂ Y) := (Module.finBasis ℂ Y).equivFun
  exact ⟨(d.trans (b.restrictScalars ℝ)).toContinuousLinearEquiv⟩

/-- The complex dimension of the total space is obtained from a
genuine chart of one fiber. -/
theorem chart_model [FiniteDimensional ℝ E] (n : ℕ)
    (C : OpenPartialHomeomorph E F) {x : E} (hx : x ∈ C.source)
    (hc : ContDiffAt ℝ ∞ C x) (hd : ContDiffAt ℝ ∞ C.symm (C x)) :
    ∃ m : ℕ, Nonempty ((Coord n × E) ≃L[ℝ] Coord m) := by
  have he := (hc.differentiableAt (by simp)).hasFDerivAt
  have hi := (hd.differentiableAt (by simp)).hasFDerivAt
  have hl := (hi.comp x he).unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq
    ((C.open_source.eventually_mem hx).mono fun _ hy => C.left_inv hy))
  have he' : HasFDerivAt C (fderiv ℝ C x) (C.symm (C x)) := by rw [C.left_inv hx]; exact he
  have hr := (he'.comp (C x) hi).unique
    ((hasFDerivAt_id (𝕜 := ℝ) (C x)).congr_of_eventuallyEq
      ((C.open_target.eventually_mem (C.map_source hx)).mono fun _ hy => C.right_inv hy))
  let d : E ≃ₗ[ℝ] F := {
    toLinearMap := (fderiv ℝ C x).toLinearMap
    invFun := fderiv ℝ C.symm (C x)
    left_inv := fun w => DFunLike.congr_fun hl w
    right_inv := fun w => DFunLike.congr_fun hr w }
  exact model_equiv ((LinearEquiv.refl ℝ (Coord n)).prodCongr d)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
