import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRemak
import Mathlib.LinearAlgebra.Trace

/-! # Changing the frame in the Atiyah trace pairing

After conjugation, the trace of the logarithmic derivative paired with
an endomorphism changes by the Čech differential of the local gauge
correction. We differentiate the inverse gauge, in the horizontal
convention of the connection forms.
-/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι V : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  {A B : Bundle O V}

private def endTrace : (V →L[ℂ] V) →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

private theorem trace_conj (T U C : V →L[ℂ] V) (inv : ∀ w, U (T w) = w) :
    endTrace (T.comp (C.comp U)) = endTrace C := by
  have h : (C.comp U).comp T = C := ContinuousLinearMap.ext fun w => congrArg C (inv w)
  exact (LinearMap.trace_comp_comm' (C.comp U).toLinearMap T.toLinearMap).trans
    (congrArg endTrace h)

theorem trace_gauge (e : CurveFrames O J)
    (F : Hom A B) (K : Hom B A) (L : Hom A A) (N : Hom B B)
    (left : ∀ i s, s ∈ O i → ∀ w, K.matrix i s (F.matrix i s w) = w)
    (right : ∀ i s, s ∈ O i → ∀ w, F.matrix i s (K.matrix i s w) = w)
    (intertwine : ∀ i s, s ∈ O i → ∀ w, F.matrix i s (L.matrix i s w) = N.matrix i s (F.matrix i s w)) :
    ∃ b : ι → S → ℂ →L[ℂ] ℂ,
      (∀ i, MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] ℂ) (b i) (O i)) ∧
      ∀ i j s, s ∈ O i → s ∈ O j → ∀ v,
        LinearMap.trace ℂ V ((L.matrix j s).comp
          ((e.D i (A.T i j) s v).comp (A.T j i s))).toLinearMap -
        LinearMap.trace ℂ V ((N.matrix j s).comp
          ((e.D i (B.T i j) s v).comp (B.T j i s))).toLinearMap =
        b j s (J i j s v) - b i s v := by
  let C := fun i s =>
    (((N.matrix i s).comp (F.matrix i s)).postcomp V).comp (e.D i (K.matrix i) s)
  refine ⟨fun i s => endTrace.comp (C i s), ?_, ?_⟩
  · intro i s hi
    have hn := (O i).isOpen.mem_nhds hi
    have nf := ((N.hol i).mdifferentiableAt hn).clm_comp ((F.hol i).mdifferentiableAt hn)
    have hc := (nf.clm_postcomp (F₁ := V)).clm_comp (e.hol_D hi (K.hol i))
    exact ((mdifferentiableAt_const (c := endTrace)).clm_comp hc).mdifferentiableWithinAt
  · intro i j s hi hj v
    let X := (L.matrix j s).comp ((e.D i (A.T i j) s v).comp (A.T j i s))
    let Y := (N.matrix j s).comp ((e.D i (B.T i j) s v).comp (B.T j i s))
    have mat : Y + C j s (J i j s v) =
        (B.T i j s).comp ((C i s v).comp (B.T j i s)) +
        (F.matrix j s).comp (X.comp (K.matrix j s)) := by
      apply ContinuousLinearMap.ext
      intro w
      have h := congrArg (fun z => N.matrix j s (F.matrix j s z))
        (K.differentiated e i j s hi hj v (B.T j i s w))
      rw [B.cocycle j i j s hj hi hj, B.refl j s hj, map_add, map_add, map_add, map_add,
        right j s hj, F.comm i j s hi hj, N.comm i j s hi hj] at h
      change N.matrix j s (e.D i (B.T i j) s v (B.T j i s w)) +
          N.matrix j s (F.matrix j s (e.D j (K.matrix j) s (J i j s v) w)) =
        B.T i j s (N.matrix i s (F.matrix i s (e.D i (K.matrix i) s v (B.T j i s w)))) +
          F.matrix j s (L.matrix j s (e.D i (A.T i j) s v (A.T j i s (K.matrix j s w))))
      rw [intertwine j s hj, ← K.comm j i s hj hi]
      exact h
    have h := congrArg endTrace mat
    rw [map_add, map_add, trace_conj _ _ _ (fun w =>
      (B.cocycle i j i s hi hj hi w).trans (B.refl i s hi w)),
      trace_conj _ _ _ (left j s hj)] at h
    change endTrace X - endTrace Y = endTrace (C j s (J i j s v)) - endTrace (C i s v)
    rw [sub_eq_sub_iff_add_eq_add, add_comm (endTrace X)]
    exact h.symm.trans (add_comm _ _)

end NonlinearHodge.PaperGeometry.Weil.Remak
