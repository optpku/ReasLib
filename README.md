# ReasLib

A shared Lean mathematics library.

The public code is in `ReasLib/`, with `ReasLib.lean` as the entry point. The Lean toolchain and dependency revisions are pinned in the accompanying configuration.

Book and paper repositories are independent inputs; their source bridges and merge machinery are kept in the integration workspace, outside this published repository.

This repository receives reviewed item commits. Full-library validation is a separate step; a publication commit alone does not certify the entire library.

Local changes are protected: automatic publication stops if this working tree is modified.
