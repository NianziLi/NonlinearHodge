import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilDiscConnections

/-! # Integrating holomorphic germs modulo constants on a fixed disc cover -/

noncomputable section
open Filter Topology TopologicalSpace
open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil

namespace ComplexFiberBundle.Geometry.WeilCriterion.HodgeCover

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

local notation "IC" => 𝓘(ℂ,ℂ)

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    (e : Remak.CurveFrames O J) {i j : ι} {x : S}

private theorem chartLimit (hi : x ∈ O i) :
    Tendsto (e.chart i).symm (𝓝 (e.chart i x)) (𝓝 x) := by
  have hx := e.mem hi
  simpa only [(e.chart i).left_inv hx] using
    ((e.chart i).continuousAt_symm ((e.chart i).map_source hx)).tendsto

private theorem germDerivative {f : S → ℂ} (hi : x ∈ O i)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt IC IC f y) :
    MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] ℂ) (e.D i f) x := by
  have near : ∀ᶠ z in 𝓝 (e.chart i x), DifferentiableAt ℂ (f ∘ (e.chart i).symm) z := by
    filter_upwards [(chartLimit e hi).eventually hf,
      (e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi))] with z hz hz'
    have h := (e.invHol i).mdifferentiableAt ((e.chart i).open_target.mem_nhds hz')
    exact mdifferentiableAt_iff_differentiableAt.mp (hz.comp z h)
  exact (MultiComplexRegularity.differentiableAt_jacobian near).mdifferentiableAt.comp _
    ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))

private theorem discPrimitive {u : S → S → ℂ}
    (disc : ∃ R, (e.chart i).target = Metric.ball 0 R)
    (hu : ∀ x, x ∈ O i → ∀ᶠ y in 𝓝 x, MDifferentiableAt IC IC (u x) y)
    (hc : ∀ x, ∀ᶠ y in 𝓝 x, ∃ c : ℂ, ∀ᶠ w in 𝓝 y, u y w = u x w + c) :
    ∃ F : S → ℂ, MDifferentiableOn IC IC F (O i) ∧
      ∀ x ∈ O i, e.D i F x = e.D i (u x) x := by
  let a := fun x => e.D i (u x) x
  obtain ⟨R,hR⟩ := disc
  apply e.exists_disc_primitive i hR a
  intro x hi
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply (germDerivative e hi (hu x hi)).congr_of_eventuallyEq
  filter_upwards [(O i).isOpen.mem_nhds hi,hc x] with y hy hc'
  obtain ⟨c,he⟩ := hc'
  have eq : u y ∘ (e.chart i).symm =ᶠ[𝓝 (e.chart i y)]
      (fun z => (u x ∘ (e.chart i).symm) z + c) :=
    (chartLimit e hy).eventually he
  change e.D i (u y) y = e.D i (u x) y
  unfold Remak.CurveFrames.D
  rw [eq.fderiv_eq, fderiv_add_const]

private theorem residualZero (hi : x ∈ O i) (hj : x ∈ O j)
    {z f g a b : S → ℂ}
    (hz : MDifferentiableAt IC IC z x)
    (hf : MDifferentiableAt IC IC f x) (hg : MDifferentiableAt IC IC g x)
    (ha : MDifferentiableAt IC IC a x) (hb : MDifferentiableAt IC IC b x)
    (hfa : e.D i f x = e.D i a x) (hgb : e.D j g x = e.D j b x)
    (he : ∀ᶠ w in 𝓝 x, z w = b w - a w) :
    e.D i (fun w => z w + f w - g w) x = 0 := by
  have hgb' : e.D i g x = e.D i b x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [← e.D_change hi hj hg,← e.D_change hi hj hb,hgb]
  have hz' : e.D i z x = e.D i b x - e.D i a x := by
    have eq : z ∘ (e.chart i).symm =ᶠ[𝓝 (e.chart i x)]
        (fun w => (b ∘ (e.chart i).symm) w - (a ∘ (e.chart i).symm) w) :=
      (chartLimit e hi).eventually he
    unfold Remak.CurveFrames.D
    rw [eq.fderiv_eq,fderiv_fun_sub (e.in_chart hi hb) (e.in_chart hi ha)]
  have h : e.D i (fun w => z w + f w - g w) x = e.D i z x + e.D i f x - e.D i g x :=
    (((e.in_chart hi hz).hasFDerivAt.add (e.in_chart hi hf).hasFDerivAt).sub
      (e.in_chart hi hg).hasFDerivAt).fderiv
  rw [h,hfa,hgb',hz',sub_add_cancel,sub_self]

/-- Integrate the derivative on each disc. The difference between the
input cocycle and the coboundary has derivative zero, so connected double
intersections suffice to choose a single constant on each overlap. -/
theorem integrate
    (disc : ∀ i, ∃ R, (e.chart i).target = Metric.ball 0 R)
    (conn : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j))
    (z : ι → ι → S → ℂ) (hz : ∀ i j, MDifferentiableOn IC IC (z i j) (O i ∩ O j))
    (u : ι → S → S → ℂ)
    (hu : ∀ i x, x ∈ O i → ∀ᶠ y in 𝓝 x, MDifferentiableAt IC IC (u i x) y)
    (hc : ∀ i x, ∀ᶠ y in 𝓝 x, ∃ c : ℂ, ∀ᶠ w in 𝓝 y, u i y w = u i x w + c)
    (he : ∀ i j x, x ∈ O i → x ∈ O j → ∀ᶠ w in 𝓝 x, z i j w = u j x w - u i x w) :
    ∃ (F : ι → S → ℂ) (b : ι → ι → ℂ), (∀ i, MDifferentiableOn IC IC (F i) (O i)) ∧
      ∀ i j x, x ∈ O i → x ∈ O j → z i j x = F j x - F i x + b i j := by
  choose F hF hD using fun i => discPrimitive e (disc i) (hu i) (hc i)
  have hF' (i : ι) (x : S) (hi : x ∈ O i) : MDifferentiableAt IC IC (F i) x :=
    (hF i).mdifferentiableAt ((O i).isOpen.mem_nhds hi)
  have hz' (i j : ι) (x : S) (hi : x ∈ O i) (hj : x ∈ O j) :
      MDifferentiableAt IC IC (z i j) x :=
    (hz i j).mdifferentiableAt (((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩)
  have aux (i j : ι) : ∃ c : ℂ, ∀ x, x ∈ O i → x ∈ O j → z i j x + F i x - F j x = c := by
    apply e.overlap_constant i j (conn i j) (fun x => z i j x + F i x - F j x)
    · exact fun x hi hj => ((hz' i j x hi hj).add (hF' i x hi)).sub (hF' j x hj)
    · intro x hi hj
      exact residualZero e hi hj (hz' i j x hi hj) (hF' i x hi) (hF' j x hj)
        (hu i x hi).self_of_nhds (hu j x hj).self_of_nhds (hD i x hi) (hD j x hj)
        (he i j x hi hj)
  choose b hb using aux
  refine ⟨F,b,hF,fun i j x hi hj => ?_⟩
  rw [← hb i j x hi hj]
  abel

end ComplexFiberBundle.Geometry.WeilCriterion.HodgeCover
end