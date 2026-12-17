import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFlowDescent
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E P S G ι κ η Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}

theorem Principal.hausdorff [T2Space S] [T2Space G] (pr : Principal A D H) :
    T2Space P := by
  apply t2_iff_nhds.mpr
  intro p q hn
  have ha : A.π p = A.π q :=
    tendsto_nhds_unique ((A.cπ.continuousAt (x := p)).tendsto.mono_left inf_le_left)
      ((A.cπ.continuousAt (x := q)).tendsto.mono_left inf_le_right)
  obtain ⟨C⟩ := pr.patches (A.π p)
  have hp := (C.op.preimage A.cπ).mem_nhds (show p ∈ A.π ⁻¹' C.V from C.mem)
  have hq : A.π q ∈ C.V := by rw [← ha];exact C.mem
  have hp' := (C.op.preimage A.cπ).mem_nhds (show q ∈ A.π ⁻¹' C.V from hq)
  have hb : C.ρ p = C.ρ q :=
    tendsto_nhds_unique ((C.contGroup.continuousAt hp).tendsto.mono_left inf_le_left)
      ((C.contGroup.continuousAt hp').tendsto.mono_left inf_le_right)
  calc
    p = A.R (C.ρ p) (C.σ (A.π p)) := (C.trivial p C.mem).symm
    _ = A.R (C.ρ q) (C.σ (A.π q)) := congrArg₂ A.R hb (congrArg C.σ ha)
    _ = q := C.trivial q hq

def Principal.chartHomeomorph (pr : Principal A D H) {s : S}
    (C : PrincipalPatch A D H s) :
    (A.π ⁻¹' C.V) ≃ₜ (C.V × G) where
  toFun p := (⟨A.π p.val,p.property⟩,C.ρ p.val)
  invFun y := ⟨A.R y.2 (C.σ y.1.val),by
    have he : A.π (C.σ y.1.val) = A.π (A.R y.2 (C.σ y.1.val)) :=
      (A.fibers _ _).mpr ⟨y.2,rfl⟩
    change A.π (A.R y.2 (C.σ y.1.val)) ∈ C.V
    rw [← he,C.projects _ y.1.property]
    exact y.1.property⟩
  left_inv := fun p => Subtype.ext (C.trivial p.val p.property)
  right_inv := by
    intro y
    have he : A.π (C.σ y.1.val) = A.π (A.R y.2 (C.σ y.1.val)) :=
      (A.fibers _ _).mpr ⟨y.2,rfl⟩
    exact Prod.ext (Subtype.ext (he.symm.trans (C.projects _ y.1.property)))
      (C.inverse _ y.1.property _)
  continuous_toFun := ((A.cπ.comp continuous_subtype_val).subtype_mk
    (fun p : A.π ⁻¹' C.V => p.property)).prodMk C.contGroup.domRestrict
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact pr.joint.comp (continuous_snd.prodMk (C.cont.domRestrict.comp continuous_fst))

theorem Principal.secondCountable [CompactSpace S] [SecondCountableTopology S]
    [SecondCountableTopology G] (pr : Principal A D H) : SecondCountableTopology P := by
  classical
  let C := fun s => (pr.patches s).some
  have hcov : univ ⊆ ⋃ s, (C s).V := fun s _ => mem_iUnion.mpr ⟨s,(C s).mem⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun s => (C s).V)
    (fun s => (C s).op) hcov
  let U := fun s : t => A.π ⁻¹' (C s.val).V
  let _ : ∀ s, SecondCountableTopology (U s) :=
    fun s => (pr.chartHomeomorph (C s.val)).secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
    (fun s => (C s.val).op.preimage A.cπ)
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨s,hs⟩ := mem_iUnion.mp (ht (mem_univ (A.π p)))
  obtain ⟨hs',hs''⟩ := mem_iUnion.mp hs
  exact mem_iUnion.mpr ⟨⟨s,hs'⟩,hs''⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
