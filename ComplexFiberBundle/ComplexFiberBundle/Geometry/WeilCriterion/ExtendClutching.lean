import ComplexFiberBundle.Geometry.WeilCriterion.CharacterFrames
import Mathlib.Topology.TietzeExtension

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
local notation "rot" => Clutching.turn

theorem full_turn_surj : Function.Surjective rot := by
  intro z
  obtain ⟨s,hs,e⟩ := (Circle.periodic_exp.image_Icc Real.two_pi_pos 0).symm ▸
    (show z ∈ range Circle.exp from Circle.exp_surjective _)
  rw [zero_add] at hs
  refine ⟨⟨s / (2 * Real.pi),div_nonneg hs.1 Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).mpr hs.2⟩,?_⟩
  change Circle.exp (s / (2 * Real.pi) * (2 * Real.pi)) = z
  rw [div_mul_cancel₀ _ Real.two_pi_pos.ne',e]

theorem turn_descend (l : C(I,ℂ)) (hl : l 0 = l 1) :
    ∃ u : C(Circle,ℂ), ∀ t, u (rot t) = l t := by
  have fibres (x y : I) (h : rot x = rot y) : l x = l y := by
    have mem (x : I) (hx : x ≠ 1) : x.val * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
      refine ⟨mul_nonneg x.property.1 Real.two_pi_pos.le,?_⟩
      exact mul_lt_of_lt_one_left Real.two_pi_pos (lt_of_le_of_ne x.property.2
        (fun e => hx (Subtype.ext e)))
    have inj (x y : I) (hx : x ≠ 1) (hy : y ≠ 1) (h : rot x = rot y) : x = y :=
      Subtype.ext (mul_right_cancel₀ Real.two_pi_pos.ne'
        (Circle.exp_injOn_Ico (by simp) (mem x hx) (mem y hy) h))
    by_cases hx : x = 1
    · subst x
      by_cases hy : y = 1
      · rw [hy]
      rw [inj y 0 hy zero_ne_one (by rw [←h,turn_one,turn_zero]),hl]
    by_cases hy : y = 1
    · subst y
      rw [inj x 0 hx zero_ne_one (by rw [h,turn_one,turn_zero]),hl]
    rw [inj x y hx hy h]
  choose a ha using full_turn_surj
  have hq := turn_continuous.isClosedMap.isQuotientMap turn_continuous full_turn_surj
  have he : (l ∘ a) ∘ rot = l := funext fun t => fibres _ _ (ha _)
  exact ⟨⟨l ∘ a,hq.continuous_iff.mpr (he.symm ▸ l.continuous)⟩,fun t => congrFun he t⟩

theorem extend_rim (f : C(Circle,ℂ)) :
    ∃ F : C(RoundDisk,ℂ), ∀ t, F (diskRim t) = f t := by
  have hi : Function.Injective diskRim := fun _ _ h =>
    Circle.ext (congrArg (fun z : RoundDisk => z.val) h)
  have hc : IsClosedEmbedding diskRim := diskRim.continuous.isClosedEmbedding hi
  obtain ⟨u,hu⟩ := ContinuousMap.exists_extension hc
    (⟨fun z => (f z).re,Complex.continuous_re.comp f.continuous⟩ : C(Circle,ℝ))
  obtain ⟨v,hv⟩ := ContinuousMap.exists_extension hc
    (⟨fun z => (f z).im,Complex.continuous_im.comp f.continuous⟩ : C(Circle,ℝ))
  refine ⟨⟨fun z => (u z : ℂ) + v z * Complex.I,by fun_prop⟩, fun t => ?_⟩
  have h₁ : u (diskRim t) = (f t).re := DFunLike.congr_fun hu t
  have h₂ : v (diskRim t) = (f t).im := DFunLike.congr_fun hv t
  change (u (diskRim t) : ℂ) + v (diskRim t) * Complex.I = f t
  rw [h₁,h₂,Complex.re_add_im]

/-- A based circle of complex units of winding zero extends over the disk. -/
theorem extend_zero_winding (f : C(Circle,ℂˣ)) (l : Path (1:ℂˣ) 1)
    (hl : ∀ t, l t = f (rot t))
    (hz : FundamentalGroup.fromPath (X := TopCat.of ℂˣ) (x := 1)
      (Path.Homotopic.Quotient.mk l) = 1) :
    ∃ B : C(RoundDisk,ℂˣ), ∀ z, B (diskRim z) = f z := by
  have : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
  let q := complexExponentialCover
  have hq : IsCoveringMap q := complexExponentialCover_covering
  have h0 : l.toContinuousMap 0 = q 1 := l.source.trans q.map_one.symm
  let a := hq.liftPath l.toContinuousMap 1 h0
  have ha₀ : a 0 = 1 := hq.liftPath_zero _ _ h0
  have ha₁ : a 1 = 1 := by
    have he := endpointKernelEquiv_fromPath q hq l
    rw [hz,map_one] at he
    exact he.symm
  let b : C(I,ℂ) := ⟨fun t => Multiplicative.toAdd (a t),a.continuous⟩
  obtain ⟨u,hu⟩ := turn_descend b (congrArg Multiplicative.toAdd (ha₀.trans ha₁.symm))
  obtain ⟨F,hF⟩ := extend_rim u
  refine ⟨⟨fun z => q (.ofAdd (F z)),complexExponentialCover_continuous.comp F.continuous⟩,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := full_turn_surj z
  change q (.ofAdd (F _)) = _
  rw [hF,hu]
  exact (congrFun (hq.liftPath_lifts _ _ h0) t).trans (hl t)

end NonlinearHodge.PaperGeometry.Weil.CurveCover
end
