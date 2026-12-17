import ComplexFiberBundle.Geometry.HodgeVariation.AdaptedOrbitInverse

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {P E X κ ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {j : CurveAtlas X κ} {D : Charts X (Fin 2 → ℝ) κ₀}
  {J : ι → E → E →L[ℝ] E} {L : Subgroup G} {R : Set P}

namespace AdaptedChart

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {K : ι → B × E → B →L[ℝ] E} {I : ι → B × E → E →L[ℝ] E}
  {Φ : ι → B × E → E →L[ℝ] Z} {i l : ι}


variable {p : P} {a : G} {k : η}
  (C : AdaptedChart F K I Φ i (0,A.c i p))
  (C' : AdaptedChart F K I Φ l (0,A.c l (A.R a p)))

omit [IsTopologicalGroup G] in
theorem readAt_left (pr : Principal A D H)
    {x : X} (T : PrincipalPatch A D H x) (hx : A.π p ∈ T.V)
    (hi : p ∈ (A.c i).source) (hl : A.R a p ∈ (A.c l).source) (hk : a ∈ (H.c k).source) :
    ∀ᶠ w in 𝓝 (H.c k a),
      C'.readAt H T k (C.actAt C' H k (C.chart (0,A.c i p),w)) = w := by
  let f := fun w => A.R ((H.c k).symm w) p
  have hm := (H.c k).map_source hk
  have cf : ContinuousAt f (H.c k a) :=
    pr.joint.continuousAt.comp (((H.c k).continuousAt_symm hm).prodMk continuousAt_const)
  have ef : f (H.c k a) = A.R a p := by unfold f; rw [(H.c k).left_inv hk]
  have h₁ : f (H.c k a) ∈ (A.c l).source := by rw [ef]; exact hl
  have c₁ : ContinuousAt (fun w => ((0 : B), A.c l (f w))) (H.c k a) :=
    continuousAt_const.prodMk (((A.c l).continuousAt h₁).comp cf)
  have h₂ : ((0 : B), A.c l (f (H.c k a))) ∈ C'.chart.source := by rw [ef]; exact C'.mem
  filter_upwards [(H.c k).open_target.mem_nhds hm,
    cf ((A.c l).open_source.mem_nhds h₁),c₁ (C'.chart.open_source.mem_nhds h₂)] with w hw hfw hw'
  rw [C.actAt_eq C' hi,readAt]
  change H.c k ((T.ρ p)⁻¹ * T.ρ ((A.c l).symm (C'.chart.symm (C'.chart (0,A.c l (f w)))).2)) = _
  rw [C'.chart.left_inv hw']
  dsimp only
  rw [(A.c l).left_inv hfw]
  unfold f
  rw [T.read_action pr p hx,inv_mul_cancel_left,(H.c k).right_inv hw]

end AdaptedChart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
