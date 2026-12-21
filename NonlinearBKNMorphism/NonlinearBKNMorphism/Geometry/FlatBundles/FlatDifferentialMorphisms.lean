import NonlinearBKNMorphism.Geometry.FlatBundles.FlatDifferentialAtlas

/-! # Geometric morphisms and horizontal differentials -/

noncomputable section
open Set Filter Topology CategoryTheory
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

universe u
variable {X X' B Y Y' : ComplexManifold.{u}} {f : X.carrier → B.carrier} {g : X'.carrier → B.carrier}
  {s : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
  {s' : ∀ x, TangentSequence.HorizontalLift (E := X'.model) (B := B.model) g x}
  {ι κ : Type u}
  (A : HorizontalProducts X B Y f s ι) (D : HorizontalProducts X' B Y' g s' κ)
  (F : X ⟶ X') (over : ∀ x, g (F.toFun x) = f x)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IX'" => 𝓘(ℂ,X'.model)
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IY'" => 𝓘(ℂ,Y'.model)

/-- The coordinate expression of a total-space morphism on a fixed
horizontal plaque. Its first component is already forced by projection. -/
def fiberLabel (i : ι) (j : κ) (y : Y.carrier) (b : B.carrier) : Y'.carrier :=
  (D.chart j (F.toFun ((A.chart i).toOpenPartialHomeomorph.symm (b,y)))).2

include over in
/-- The condition on morphisms used in the paper is equivalent to a
locally constant dependence on the base in horizontal product charts. -/
theorem preserves_horizontal_iff_fiberLabel_locallyConstant :
    (∀ x v, mfderiv IX IX' F.toFun x ((s x).val v) = (s' (F.toFun x)).val v) ↔
    (∀ i j y, IsLocallyConstant (fun b : ↑((A.chart i).baseSet ∩ (D.chart j).baseSet) =>
      A.fiberLabel D F i j y b.val)) := by
  constructor
  · intro preserve i j y
    let p (b : B.carrier) := (A.chart i).toOpenPartialHomeomorph.symm (b,y)
    let l (z : X'.carrier) := (D.chart j z).2
    have proj (b : B.carrier) (hb : b ∈ (A.chart i).baseSet) :
        g (F.toFun (p b)) = b :=
      (over _).trans ((A.chart i).proj_symm_apply' hb)
    apply locallyConstant_of_mfderiv_zero B Y' ((A.chart i).open_baseSet.inter (D.chart j).open_baseSet)
    · intro b hb
      have hgb : g (F.toFun (p b)) ∈ (D.chart j).baseSet := by
        rw [proj b hb.1]
        exact hb.2
      change MDifferentiableAt IB IY' (l ∘ F.toFun ∘ p) b
      exact (D.label_diff j hgb).comp b ((F.holomorphic _).comp b (A.plaque_diff i hb.1 y))
    · intro b hb
      have hgb : g (F.toFun (p b)) ∈ (D.chart j).baseSet := by
        rw [proj b hb.1]
        exact hb.2
      change mfderiv IB IY' (l ∘ F.toFun ∘ p) b = 0
      rw [mfderiv_comp b (D.label_diff j hgb) ((F.holomorphic _).comp b (A.plaque_diff i hb.1 y)),
        mfderiv_comp b (F.holomorphic _) (A.plaque_diff i hb.1 y)]
      apply ContinuousLinearMap.ext
      intro v
      change mfderiv IX' IY' l (F.toFun (p b)) (mfderiv IX IX' F.toFun (p b)
        (mfderiv IB IX p b v)) = 0
      rw [show mfderiv IB IX p b v = (s (p b)).val v from A.horizontal i b hb.1 y v]
      exact (congrArg (mfderiv IX' IY' l (F.toFun (p b))) (preserve (p b) v)).trans
        (D.label_kills_horizontal j hgb v)
  · intro hloc x v
    let b := f x
    let i := A.indexAt b
    let j := D.indexAt b
    let e := A.chart i
    let d := D.chart j
    have he : b ∈ e.baseSet := A.covers b
    have hd : b ∈ d.baseSet := D.covers b
    let W := e.baseSet ∩ d.baseSet
    have hW : IsOpen W := e.open_baseSet.inter d.open_baseSet
    have hb : b ∈ W := ⟨he,hd⟩
    let y := (e x).2
    let p (z : B.carrier) := e.toOpenPartialHomeomorph.symm (z,y)
    have px : p b = x := e.symm_apply_mk_proj (e.mem_source.2 he)
    let z := (d (F.toFun x)).2
    let q (t : B.carrier) := d.toOpenPartialHomeomorph.symm (t,z)
    have qx : q b = F.toFun x := by
      have eq : g (F.toFun x) = b := over x
      have src := d.mem_source.2 (eq.symm ▸ hd)
      change d.toOpenPartialHomeomorph.symm (b,(d (F.toFun x)).2) = _
      rw [← eq]
      exact d.symm_apply_mk_proj src
    have locally := (IsLocallyConstant.iff_eventually_eq _).mp (hloc i j y) ⟨b,hb⟩
    have mem : ∀ᶠ t in 𝓝 b, A.fiberLabel D F i j y t = A.fiberLabel D F i j y b :=
      nhdsWithin_eq_nhds.2 (hW.mem_nhds hb) ▸ (eventually_nhds_subtype_iff W ⟨b,hb⟩ _).mp locally
    have eq : F.toFun ∘ p =ᶠ[𝓝 b] q := by
      filter_upwards [hW.mem_nhds hb, mem] with t ht hl
      have hgt : g (F.toFun (p t)) = t := (over _).trans (e.proj_symm_apply' ht.1)
      have src : F.toFun (p t) ∈ d.source := d.mem_source.2 (hgt.symm ▸ ht.2)
      have hlabel : (d (F.toFun (p t))).2 = (d (F.toFun (p b))).2 := hl
      rw [px] at hlabel
      have et : d (F.toFun (p t)) = (t,z) :=
        Prod.ext ((d.proj_toFun _ src).trans hgt) hlabel
      change F.toFun (p t) = d.toOpenPartialHomeomorph.symm (t,z)
      rw [← et]
      exact (d.toOpenPartialHomeomorph.left_inv src).symm
    have chain := (mfderiv_comp b (F.holomorphic (p b)) (A.plaque_diff i he y))
    rw [eq.mfderiv_eq] at chain
    have hv := congrArg (fun u : B.model →L[ℂ] X'.model => u v) chain
    change mfderiv IB IX' q b v = mfderiv IX IX' F.toFun (p b) (mfderiv IB IX p b v) at hv
    rw [show mfderiv IB IX p b v = (s (p b)).val v from A.horizontal i b he y v,
      show mfderiv IB IX' q b v = (s' (q b)).val v from D.horizontal j b hd z v, px,qx] at hv
    exact hv.symm

end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
