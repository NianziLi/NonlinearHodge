import NonlinearBKNMorphism.Geometry.FlatBundles.CoveringByPathClasses
import Mathlib.Topology.Order.T5

/-! Universal covers from the space of based path classes. -/

open Set Filter
open scoped Topology unitInterval
open Path.Homotopic

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.PathCover

set_option maxHeartbeats 2400000

universe u

variable {S : Type u} [TopologicalSpace S] {o : S}

open NonlinearHodge.PaperGeometry.Suspension

variable {x y : S}

/-- Lift a path by adjoining successive initial pieces to the label of
the initial point. The endpoint casts do not change the actual path. -/
def tracePath (p : Path.Homotopic.Quotient o x) (γ : Path x y) (t : I) : Total o :=
  ⟨γ t,(p.cast rfl γ.source).trans (.mk (γ.subpath 0 t))⟩

theorem castLabel {x' : S} (p : Path.Homotopic.Quotient o x) (e : x' = x) :
    (⟨x',p.cast rfl e⟩ : Total o) = ⟨x,p⟩ := by
  subst x'
  simp

theorem castBoth {x' y' : S} (p : Path.Homotopic.Quotient o x) (q : Path.Homotopic.Quotient x y) (e : x' = x) (d : y' = y) :
    (⟨y',(p.cast rfl e).trans (q.cast e d)⟩ : Total o) = ⟨y,p.trans q⟩ := by
  subst x' y'
  simp

theorem traceStart (p : Path.Homotopic.Quotient o x) (γ : Path x y) :
    tracePath p γ 0 = ⟨x,p⟩ := by
  unfold tracePath
  rw [Path.subpath_self,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl]
  exact castLabel p γ.source

theorem traceEnd (p : Path.Homotopic.Quotient o x) (γ : Path x y) :
    tracePath p γ 1 = ⟨y,p.trans (.mk γ)⟩ := by
  unfold tracePath
  rw [Path.subpath_zero_one,Path.Homotopic.Quotient.mk_cast]
  exact castBoth p _ γ.source γ.target

theorem traceContinuous (p : Path.Homotopic.Quotient o x) (γ : Path x y) :
    Continuous (tracePath p γ) := by
  apply continuous_def.mpr
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨U,hU,htU,inside⟩ := openCriterion.mp hW (tracePath p γ t) ht
  have hn : γ ⁻¹' U ∈ 𝓝 t := (hU.preimage γ.continuous).mem_nhds htU
  filter_upwards [ordConnectedComponent_mem_nhds.mpr hn] with s hs
  apply inside
  refine ⟨γ.subpath t s,?_,?_⟩
  · intro v
    have h : γ.subpath t s v ∈ range (γ.subpath t s) := mem_range_self v
    rw [Path.range_subpath] at h
    obtain ⟨r,hr,er⟩ := h
    exact (congrArg (fun z => z ∈ U) er).mp ((show uIcc t s ⊆ γ ⁻¹' U from hs) hr)
  · change ((p.cast rfl γ.source).trans (.mk (γ.subpath 0 t))).trans
      (.mk (γ.subpath t s)) = (p.cast rfl γ.source).trans (.mk (γ.subpath 0 s))
    rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.mk_subpath_trans_mk_subpath]

theorem joinedFromOrigin (a : Total o) : Joined (⟨o,.refl o⟩ : Total o) a := by
  obtain ⟨y,q⟩ := a
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective q
  refine ⟨⟨⟨tracePath (.refl o) γ, traceContinuous _ _⟩,traceStart _ _,?_⟩⟩
  change tracePath (.refl o) γ 1 = _
  rw [traceEnd,Path.Homotopic.Quotient.refl_trans,hγ]

variable (cov : IsCoveringMap (Total.point : Total o → S))
include cov

theorem readEndpoint {a b : Total o} (q : Path.Homotopic.Quotient a b) :
    a.label.trans (q.map ⟨Total.point,cov.continuous⟩) = b.label := by
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let δ := γ.map cov.continuous
  have e : tracePath a.label δ = γ :=
    cov.eq_of_comp_eq (traceContinuous _ _) γ.continuous rfl 0
      ((traceStart _ _).trans γ.source.symm)
  have h : (⟨b.point,a.label.trans (.mk δ)⟩ : Total o) = ⟨b.point,b.label⟩ :=
    (traceEnd a.label δ).symm.trans ((congrFun e 1).trans γ.target)
  rw [← Path.Homotopic.Quotient.mk_map]
  exact eq_of_heq (Total.mk.inj h).2

/-- Paths from the origin reach every point. Between fixed endpoints
their projections have the same homotopy class by cancellation of the
initial label. Injectivity for a covering finishes the proof. -/
theorem simplyConnected : SimplyConnectedSpace (Total o) := by
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨⟨⟨⟨o,.refl o⟩⟩,fun a b =>
    (joinedFromOrigin a).symm.trans (joinedFromOrigin b)⟩,?_⟩
  intro a b
  constructor
  intro p q
  apply cov.injective_path_homotopic_map
  have e := congrArg (fun r => a.label.symm.trans r)
    ((readEndpoint cov p).trans (readEndpoint cov q).symm)
  simpa only [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] using e

omit cov in
/-- Discharge precisely the topological input of the suspension construction. -/
theorem universal (S : Type u) [TopologicalSpace S] : UniversalCoverExistence S := by
  intro hpath hloc hsc
  let o := Classical.choice (inferInstance : Nonempty S)
  let h := covering o hsc
  let : SimplyConnectedSpace (Total o) := simplyConnected h
  exact ⟨{ total := Total o, projection := Total.point, covering := h }⟩

end ComplexFiberBundle.Geometry.FlatBundles.PathCover

end
