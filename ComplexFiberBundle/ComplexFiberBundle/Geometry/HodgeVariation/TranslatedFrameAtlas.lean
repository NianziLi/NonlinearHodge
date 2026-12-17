import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalReindex
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFrameCoordinates

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)


/-- Include all translates, not just the images of the unit sections. -/
def chartFamily (i : κ × η × G) := U.principalChart pr i.1 i.2.1 i.2.2

variable (h : FrameAtlas.Compatible A (U.chartFamily pr))

def frameAtlas (h : FrameAtlas.Compatible A (U.chartFamily pr)) :
    Atlas P (ℂ × Z) S G (κ × η × G) where
  c := U.chartFamily pr
  cover p := by
    obtain ⟨i,k,g,hg⟩ := U.chart_cover pr p
    exact ⟨(i,k,g),hg⟩
  change a b _ hx hp := FrameAtlas.chart_change h a b hx hp
  π := A.π
  cπ := A.cπ
  oπ := A.oπ
  sur := A.sur
  R := A.R
  cR := A.cR
  fibers := A.fibers
  tr i g := (i.1,i.2.1,i.2.2*g)
  tr_target _ _ := rfl
  tr_inv := by
    rintro ⟨i,k,g⟩ t y hy
    change A.R ((H.c k).symm y.2 * (g*t)) (U.σ i y.1) =
      A.R t (A.R ((H.c k).symm y.2 * g) (U.σ i y.1))
    rw [pr.act,mul_assoc]

theorem frameAtlas_principal :
    Principal (U.frameAtlas pr h) D H ∧
    SmoothBundleMap A (U.frameAtlas pr h) id ∧
    SmoothBundleMap (U.frameAtlas pr h) A id :=
  ⟨FrameAtlas.principal h pr rfl rfl, fun p i a hi ha => h.forward a i p hi ha,
    fun p a i ha hi => h.inverse a i p hi ha⟩

theorem unit_inverse (i : κ) (k : η) (x : ℂ × Z) :
    ((U.frameAtlas pr h).c (i,k,1)).symm x = A.R ((H.c k).symm x.2) (U.σ i x.1) := by
  change A.R ((H.c k).symm x.2 * 1) (U.σ i x.1) = _
  rw [mul_one]

theorem unit_apply {i : κ} {x : S} (hi : x ∈ (j.e i).source) (k : η) (g : G) :
    (U.frameAtlas pr h).c (i,k,1) (A.R g (U.sectionAt i x)) =
      (j.e i x,H.c k g) := by
  have hp : A.π (A.R g (U.sectionAt i x)) = x :=
    ((A.fibers _ _).mpr ⟨g,rfl⟩).symm.trans (U.projects i x hi)
  change (j.e i (A.π (A.R g (U.sectionAt i x))),
    H.c k (U.ratio pr i (A.R g (U.sectionAt i x)) * (1 : G)⁻¹)) = _
  rw [hp,U.ratio_eq pr hi rfl,inv_one,mul_one]

theorem unit_mem {i : κ} {x : S} (hi : x ∈ (j.e i).source) {k : η} {g : G}
    (hg : g ∈ (H.c k).source) :
    A.R g (U.sectionAt i x) ∈ ((U.frameAtlas pr h).c (i,k,1)).source := by
  change A.π (A.R g (U.sectionAt i x)) ∈ (j.e i).source ∧
    U.ratio pr i (A.R g (U.sectionAt i x)) * (1 : G)⁻¹ ∈ (H.c k).source
  have hp : A.π (A.R g (U.sectionAt i x)) = x :=
    ((A.fibers _ _).mpr ⟨g,rfl⟩).symm.trans (U.projects i x hi)
  rw [hp,U.ratio_eq pr hi rfl,inv_one,mul_one]
  exact ⟨hi,hg⟩

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
