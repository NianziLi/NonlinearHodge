import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamReconstruction

/-! # Descent of local markings on the fibers

One can specify nonabelian Hodge maps into a model fiber on each
trivializing base domain. They assemble uniquely if they transform
by the given transition maps and have the prescribed Betti germs.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open FlatCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S X Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {ι : Type w} {κ : Type u} {a : VariationAtlas.{u,v,w} D ι}
  {π : X.carrier → S.carrier}
  {τ : ∀ z, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π z}
  {A : HorizontalProducts X S Y π τ κ}

/-- Set-theoretic markings over the individual base domains. The overlap
condition involves the transition functions of the external flat space. -/
structure MarkedFiberData (a : VariationAtlas.{u,v,w} D ι)
    (A : HorizontalProducts X S Y π τ κ) where
  label : ∀ j s, s ∈ (A.chart j).baseSet → {x // D.projection x = s} ≃ Y.carrier
  overlap : ∀ i j s hi hj x,
    A.core.coordChange i j s (label i s hi x) = label j s hj x
  germ : ∀ x : D.total.carrier, ∃ (i : ι) (hx : x ∈ a.domain i) (j : κ),
    D.projection x ∈ (A.chart j).baseSet ∧
      ∃ c : (a.chart i x hx).FiberCoordinate Y, ∀ᶠ y in 𝓝 x,
        ∀ hy : D.projection y ∈ (A.chart j).baseSet,
          c.readout y = label j (D.projection y) hy ⟨y,rfl⟩

namespace MarkedFiberData

variable (F : MarkedFiberData a A)

/-- The inverse flat chart on a single geometric fiber. -/
def frame (A : HorizontalProducts X S Y π τ κ) (j : κ) (s : S.carrier)
    (hs : s ∈ (A.chart j).baseSet) : Y.carrier ≃ {z // π z = s} where
  toFun y := ⟨(A.chart j).toOpenPartialHomeomorph.symm (s,y),(A.chart j).proj_symm_apply' hs⟩
  invFun z := (A.chart j z.val).2
  left_inv y := congrArg Prod.snd ((A.chart j).apply_symm_apply' hs)
  right_inv z := by
    apply Subtype.ext
    have hz := (A.chart j).mem_source.mpr (show π z.val ∈ (A.chart j).baseSet from
      z.property.symm ▸ hs)
    exact (congrArg (fun t => (A.chart j).toOpenPartialHomeomorph.symm (t,(A.chart j z.val).2))
      z.property.symm).trans ((A.chart j).symm_apply_mk_proj hz)

def gluedFiber (s : S.carrier) : {x // D.projection x = s} ≃ {z // π z = s} :=
  (F.label (A.indexAt s) s (A.covers s)).trans (frame A (A.indexAt s) s (A.covers s))

theorem gluedFiber_label (j : κ) (s : S.carrier) (hs : s ∈ (A.chart j).baseSet)
    (x : {x // D.projection x = s}) :
    (A.chart j (F.gluedFiber s x).val).2 = F.label j s hs x :=
  F.overlap (A.indexAt s) j s (A.covers s) hs x

/-- The selected index in the atlas does not affect the resulting map. -/
theorem gluedFiber_eq (j : κ) (s : S.carrier) (hs : s ∈ (A.chart j).baseSet) :
    F.gluedFiber s = (F.label j s hs).trans (frame A j s hs) := by
  apply Equiv.ext
  intro x
  apply (frame A j s hs).symm.injective
  exact (F.gluedFiber_label j s hs x).trans ((frame A j s hs).symm_apply_apply _).symm

def glue : DeRhamComparison a A where
  fiber := F.gluedFiber
  compatible x := by
    obtain ⟨i,hx,j,hj,c,e⟩ := F.germ x
    refine ⟨i,hx,j,hj,c,?_⟩
    have near := (D.projection.holomorphic x).continuousAt.eventually_mem
      ((A.chart j).open_baseSet.mem_nhds hj)
    filter_upwards [e,near] with y ey hy
    exact (ey hy).trans (F.gluedFiber_label j (D.projection y) hy ⟨y,rfl⟩).symm

def Realizes (G : DeRhamComparison a A) : Prop :=
  ∀ j s hs (x : {x // D.projection x = s}), (A.chart j (G.fiber s x).val).2 = F.label j s hs x

theorem glue_unique (G : DeRhamComparison a A) (he : F.Realizes G) : G = F.glue := by
  have eq : G.fiber = F.gluedFiber := by
    funext s
    apply Equiv.ext
    intro x
    apply (frame A (A.indexAt s) s (A.covers s)).symm.injective
    exact (he _ _ (A.covers s) x).trans (F.gluedFiber_label _ _ (A.covers s) x).symm
  cases G
  unfold glue
  congr

/-- Every comparison gives local labels on the original flat cover. -/
def restrict (G : DeRhamComparison a A) : MarkedFiberData a A where
  label j s hs := (G.fiber s).trans (frame A j s hs).symm
  overlap i j s hi _ x := by
    let z := G.fiber s x
    change (A.chart j ((frame A i s hi) ((frame A i s hi).symm z)).val).2 =
      (A.chart j z.val).2
    rw [Equiv.apply_symm_apply]
  germ x := by
    obtain ⟨i,hx,j,hj,c,e⟩ := G.compatible x
    exact ⟨i,hx,j,hj,c,e.mono fun _ ey _ => ey⟩

/-- Local marking data and global comparisons determine each other. -/
def comparisonEquiv (a : VariationAtlas.{u,v,w} D ι) (A : HorizontalProducts X S Y π τ κ) :
    MarkedFiberData a A ≃ DeRhamComparison a A where
  toFun := glue
  invFun := restrict
  left_inv d := by
    have he : (restrict d.glue).label = d.label := by
      funext j s hs
      exact Equiv.ext (d.gluedFiber_label j s hs)
    cases d
    unfold restrict
    congr
  right_inv G := ((restrict G).glue_unique G (fun _ _ _ _ => rfl)).symm

/-- Theorem 6.32 on the smooth locus, with local fiber identifications only. -/
theorem theorem_6_32_semisimple_local (h : a.SmoothPatches) :
    ∃! G : DeRhamComparison a A, F.Realizes G ∧ DeRhamReconstruction G h :=
  ⟨F.glue,⟨F.gluedFiber_label,theorem_1_16_semisimple_deRham F.glue h⟩,fun G e => F.glue_unique G e.1⟩

end MarkedFiberData

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
