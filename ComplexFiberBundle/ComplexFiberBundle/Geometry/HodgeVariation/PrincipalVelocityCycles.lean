import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalDeformationJet

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates

variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

include hg hn in
theorem same_class {v w : Values A Z} {a b : FrameDeformation P D}
    (hr : C.Reads P v a) (hs : C.Reads P w b)
    (ho : v - w ∈ LinearMap.range (fixedOrbit A p)) :
    jetClass M a = jetClass M b := by
  obtain ⟨⟨Y,hy⟩,he⟩ := ho
  have h : Field A Y := hy
  apply (jetClass_eq_iff M a b).mpr
  apply (pullback_iff_frameIso M a b).mp
  refine ⟨C.projected hg h,C.term hg h,fun i z hz => ?_⟩
  obtain ⟨u,r,hw',hr',hs'⟩ := C.pull_structure hg h hn hr hs he.symm i z hz
  exact ⟨u,r,hw',hr',hs',C.pull_higgs hg h hn hr hs he.symm i z hz⟩

/-- Compare the tensor velocity in each unit frame with the cycle in
the connection splitting, before passing to the quotient. -/
def ReadsCycle (M : HitchinConnection P D) (v : Values A Z) (s : jointCycles P) : Prop :=
  ∀ i z (hz : z ∈ (j.e i).target),
    let r := v (C.idx i) (C.origin i z hz)
    (r (1,0)).1.1 = s.val.1 i z ∧
    C.τ (r (1,0)).1.2 = s.val.2.1 i z - s.val.1 i z • M.A i z ∧
    ∀ t : ℂ, C.τ (r (t,0)).2 = t • s.val.2.2 i z + star t • (s.val.1 i z • higgsPart P i z)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem readsCycle_iff {v : Values A Z} {a : FrameDeformation P D} :
    C.ReadsCycle M v (readJet M a) ↔ C.Reads P v a := by
  have he (i : ι) (z : ℂ) :
      (readJet M a).val.2.1 i z - (readJet M a).val.1 i z • M.A i z = a.B.val i z :=
    add_sub_cancel_right (a.B.val i z) (a.m.v i z • M.A i z)
  simp only [ReadsCycle,he]
  rfl

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem realize_cycle {v : Values A Z} {s : jointCycles P}
    (hr : C.ReadsCycle M v s) : ∃ a, C.Reads P v a ∧ readJet M a = s := by
  obtain ⟨m,b,q,h,e⟩ := s.property
  have eq : readJet M (writeJet M h) = s :=
    (read_write M h).trans (Subtype.ext e.symm)
  exact ⟨writeJet M h,(C.readsCycle_iff M).mp (eq.symm ▸ hr),eq⟩

include hg hn in
theorem cycle_class {v w : Values A Z} {s t : jointCycles P}
    (hr : C.ReadsCycle M v s) (hs : C.ReadsCycle M w t)
    (ho : v - w ∈ LinearMap.range (fixedOrbit A p)) :
    (jointGauges P).mkQ s = (jointGauges P).mkQ t := by
  obtain ⟨a,ha,rfl⟩ := C.realize_cycle M hr
  obtain ⟨b,hb,rfl⟩ := C.realize_cycle M hs
  exact congrArg (tangentCoordinates M) (C.same_class hg hn M ha hb ho)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem cycle_add {v w : Values A Z} {s t : jointCycles P}
    (hr : C.ReadsCycle M v s) (hs : C.ReadsCycle M w t) :
    C.ReadsCycle M (v + w) (s + t) := by
  intro i z hz r
  obtain ⟨h₁,h₂,h₃⟩ := hr i z hz
  obtain ⟨h₄,h₅,h₆⟩ := hs i z hz
  refine ⟨congrArg₂ (· + ·) h₁ h₄,?_,fun u => ?_⟩
  · change C.τ (((v (C.idx i) (C.origin i z hz) (1,0)).1.2) +
      (w (C.idx i) (C.origin i z hz) (1,0)).1.2) =
      (s.val.2.1 i z + t.val.2.1 i z) - (s.val.1 i z + t.val.1 i z) • M.A i z
    rw [map_add,h₂,h₅,add_smul]
    abel
  · change C.τ ((v (C.idx i) (C.origin i z hz) (u,0)).2 +
      (w (C.idx i) (C.origin i z hz) (u,0)).2) =
      u • (s.val.2.2 i z + t.val.2.2 i z) +
      star u • ((s.val.1 i z + t.val.1 i z) • higgsPart P i z)
    rw [map_add,h₃,h₆,add_smul,smul_add,smul_add]
    abel

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem cycle_scale {v w : Values A Z} {s : jointCycles P}
    (hr : C.ReadsCycle M v s) (c : ℂ)
    (hw : ∀ i z (hz : z ∈ (j.e i).target) u,
      w (C.idx i) (C.origin i z hz) u = c • v (C.idx i) (C.origin i z hz) u) :
    C.ReadsCycle M w (c • s) := by
  intro i z hz
  obtain ⟨h₁,h₂,h₃⟩ := hr i z hz
  dsimp only
  rw [hw i z hz,Prod.smul_fst,Prod.smul_snd,Prod.smul_fst,map_smul,h₁,h₂]
  refine ⟨rfl,?_,fun u => ?_⟩
  · rw [smul_sub,smul_smul]
    rfl
  · rw [hw i z hz,Prod.smul_snd,map_smul,h₃,smul_add,smul_comm c u,smul_comm c (star u),smul_smul c]
    rfl

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
