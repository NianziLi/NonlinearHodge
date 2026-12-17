import ComplexFiberBundle.Geometry.HodgeVariation.SmoothIntoGroup
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalProductCoordinates

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes

set_option maxHeartbeats 2400000

variable {B S P E G κ η ι Z : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [TopologicalSpace P] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {A : Atlas P E S G ι} {H : Charts G Z η} {s : S}


namespace Box

variable (R : Box B A D H s) [IsTopologicalGroup G] [FiniteDimensional ℂ Z] {e : η}

theorem toCoord_smooth (hg : ComplexSemisimple H e) (pr : Principal A D H)
    (p : B × E) (hp : p ∈ R.domain) : ContDiffAt ℝ ∞ R.toCoord p := by
  obtain ⟨hi,hv,hc,hw,hj⟩ := hp
  have hx : Into D (fun q : B × E => A.π ((A.c R.i).symm q.2)) p :=
    into_projection pr contDiffAt_snd hi
  have hρ : Into H (fun q : B × E => R.C.ρ ((A.c R.i).symm q.2)) p :=
    into_gauge R.C contDiffAt_snd hi hv
  have hu := into_joint hx (contDiffAt_fst (p := p)) (R.smooth _ hw)
  have g := Into.mul hg hu hρ
  exact contDiffAt_fst.prodMk ((curve_coordinate R.L contDiffAt_fst hx hc).prodMk (g.2 R.j hj))

theorem fromCoord_smooth (hg : ComplexSemisimple H e)
    (p : B × ℂ × Z) (hp : p ∈ R.image) : ContDiffAt ℝ ∞ R.fromCoord p := by
  obtain ⟨hl,hj,hv,hw,hi⟩ := hp
  have hs : ContDiffAt ℝ ∞ (fun q : B × ℂ × Z => (q.1,q.2.1)) p := by fun_prop
  have hz : ContDiffAt ℝ ∞ (fun q : B × ℂ × Z => q.2.2) p := by fun_prop
  have hx := curve_inverse R.L hs hl
  have hu := into_joint hx (contDiffAt_fst (p := p)) (R.smooth _ hw)
  have hg' := Into.mul hg (Into.inv hg hu) (into_inverse hz hj)
  exact contDiffAt_fst.prodMk (principal_product R.C hx hg' hv hi)

end Box

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
